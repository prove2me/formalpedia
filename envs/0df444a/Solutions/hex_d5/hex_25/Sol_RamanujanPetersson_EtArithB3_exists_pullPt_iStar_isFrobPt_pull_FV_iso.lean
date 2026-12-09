-- Prove2me | solution 1 for RamanujanPetersson.EtArithB3.exists_pullPt_iStar_isFrobPt_pull_FV_iso
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:26:39.023036+00:00
-- url     : https://prove2.me/submissions/e5fd9840-94da-418c-9317-83f6d4954cae

import Mathlib
import Definitions.hex_d8.hex_96.Def_RPLib_FX_EtArithB3_007
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open RamanujanPetersson RamanujanPetersson.GalCover RamanujanPetersson.CurveCoh RamanujanPetersson.Lefschetz
  RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] RamanujanPetersson.GalCover.grp

theorem solution
    {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
    [IsFractionRing B L] [IsIntegrallyClosed B] [IsNoetherianRing B] [Algebra A B]
    (hs : Function.Surjective (algebraMap A B)) (P : Ideal A) [P.IsPrime]
    (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0) [IsDiscreteValuationRing (Localization.AtPrime P)] :
    ∃ (w : proChart A K A →+* proChart B L B) (i : Pi1 B L →* Pi1 A K),
      (∀ a : A, w (algebraMap A (proChart A K A) a) = algebraMap B (proChart B L B) (algebraMap A B a)) ∧
      (∀ (σ : Pi1 B L) (b : proChart A K A), w (i σ • b) = σ • w b) ∧
      Continuous i ∧
      (∀ (Ω : Type) [Field Ω] (Fr : Ω →+* Ω) (u : B →+* Ω) (F : Pi1 B L),
        IsFrobPt B L Fr u F → IsFrobPt A K Fr (u.comp (algebraMap A B)) (i F)) ∧
      ∀ (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)
        (Λ : Type) [CommRing Λ] (V : Type) [AddCommGroup V] [Module Λ V] [Module.Finite Λ V]
        (ρ : Representation Λ (coverOf A K L1 hL1).G V),
        ∃ (L2 : IntermediateField L (AlgebraicClosure L)) (hL2 : L2 ∈ unramSet B L)
          (ρ2 : Representation Λ (coverOf B L L2 hL2).G V),
          (∀ g : Pi1 B L, piRep L2 hL2 Λ ρ2 g = piRep L1 hL1 Λ ρ (i g)) ∧
          Nonempty ((pull (Spec.map (CommRingCat.ofHom (algebraMap A B))) Λ).obj
            (FV (coverOf A K L1 hL1) Λ ρ) ≅ FV (coverOf B L L2 hL2) Λ ρ2) := by
  obtain ⟨w, hw⟩ := RamanujanPetersson.EtArithB3.exists_pullPt (K := K) (L := L) hs P hP
  exact ⟨w, RamanujanPetersson.EtArithB3.iStar w hw, hw, RamanujanPetersson.EtArithB3.iStar_spec w hw,
    RamanujanPetersson.EtArithB3.continuous_iStar w hw,
    fun Ω _ Fr u F hF => RamanujanPetersson.EtArithB3.isFrobPt_iStar w hw Fr u hF,
    fun L1 hL1 Λ _ V _ _ _ ρ => RamanujanPetersson.EtArithB3.pull_FV_iso w hw L1 hL1 Λ ρ⟩
