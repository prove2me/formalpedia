-- Prove2me | solution 1 for RamanujanPetersson.EtArithC2.exists_stalk_equiv_inertiaInvariants_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T01:33:45.301041+00:00
-- url     : https://prove2.me/submissions/2b862872-950e-40eb-8872-05f31dc6fa56

import Mathlib
import Definitions.hex_c2.hex_b1.Def_RPLib_FX_EtArithC2_014
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtArithP RamanujanPetersson.EtArithC2

theorem solution
    {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))
    {Λ : Type} [CommRing Λ] (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)
    (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map
      (((resAdj (pullback.fst (p1Chart k s) j) Λ).homEquiv H
        ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) e.inv)).hom)
    (K₀ : Type) [Field K₀] [Algebra k[X] K₀] [IsFractionRing k[X] K₀]
    (τA : k[X] ≃+* k[X]) (τK : K₀ ≃+* K₀)
    (s₀ : RamanujanPetersson.maxUnram k[X] K₀ ≃+* RamanujanPetersson.maxUnram k[X] K₀)
    (hs₀ : ∀ c : K₀, s₀ (algebraMap K₀ (RamanujanPetersson.maxUnram k[X] K₀) c) =
      algebraMap K₀ (RamanujanPetersson.maxUnram k[X] K₀) (τK c))
    (hτ : ∀ a : k[X], τK (algebraMap k[X] K₀ a) = algebraMap k[X] K₀ (τA a))
    (τk : k ≃+* k) (φH : (pull (RamanujanPetersson.EtArithA.specAut τA).hom Λ).obj H ≅ H)
    (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ A1 k)
    (hP : IsPtOver (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) r x)
    (hS : ∀ i, PtSep (orbitPt (RamanujanPetersson.EtArithA.sigK τk) (RamanujanPetersson.EtArithA.specAut τA) x i))
    (hC : ∀ i, IsClosed ({ptCtr (orbitPt (RamanujanPetersson.EtArithA.sigK τk)
      (RamanujanPetersson.EtArithA.specAut τA) x i)} : Set (A1 k)))
    (hxs : ptCtr x = p1Pt k s) :
    ∃ E : ((RamanujanPetersson.EtArithA.kPt x).stalkF Λ).obj H ≃ₗ[Λ]
        RamanujanPetersson.EtCompact.GenTr.invH (EssSurj.fibRep A K G hG) (inertP1 K j s),
      (∀ y, (E y : stalk Λ G (GenBr.genPt A)) =
        (genP1 j s H G e).hom.hom ((RamanujanPetersson.EtSpecial.spMap k k[X] (p1Pt k s)
          (isClosed_p1Pt k s hs) H).hom ((kSt s H x (hS 0) hxs).hom.hom y))) ∧
      ∃ g : ℕ → Gal (GenBr.genPt k[X]),
        (∀ i < r, RamanujanPetersson.EtArithB1.StepCond k k[X] K₀ τA s₀ τK hs₀ hτ τk x g i) ∧
        ∀ y, (E (arithPtL τk (RamanujanPetersson.EtArithA.specAut τA) ⟨H, φH⟩ r x hP y) :
            stalk Λ G (GenBr.genPt A)) =
          RamanujanPetersson.EtArithB1.wordL (fun i =>
            frobGen j s H G e K₀ τA s₀ τK hs₀ hτ φH ∘ₗ
              galRep Λ G (GenBr.genPt A) (RamanujanPetersson.EtCompact.GenTr.thetaP1 j s (g i))) r (E y) := by
  exact ⟨kEquivH K j s hs H G hG e hu x (hS 0) hxs,
    fun y => (kEquivH_val K j s hs H G hG e hu x (hS 0) hxs y).trans (spP1_val K j s hs H G hG e _),
    kEquivH_arithPt K j s hs H G hG e hu K₀ τA s₀ τK hs₀ hτ τk φH r x hP hS hC hxs⟩
