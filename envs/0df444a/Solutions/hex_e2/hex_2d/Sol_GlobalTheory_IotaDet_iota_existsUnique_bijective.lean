-- Prove2me | solution 1 for GlobalTheory.IotaDet.iota_existsUnique_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:37:21.545546+00:00
-- url     : https://prove2.me/submissions/0b1dcc60-c613-4df2-90d9-c6812d68fd39

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
import Theorems.hex_b5.hex_01.Thm_GlobalTheory_IotaDet_exists_unique_wedge_map
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_IotaDet_lieRank_eq_finrank
import Theorems.hex_46.hex_f1.Thm_GlobalTheory_IotaDet_ringHom_padicInt_eq
import Theorems.hex_94.hex_0f.Thm_GlobalTheory_IotaDet_datum_equivariant
import Theorems.hex_68.hex_f0.Thm_GlobalTheory_IotaDet_hodgeTate_exact
import Theorems.hex_19.hex_71.Thm_GlobalTheory_IotaDet_exists_projector
import Theorems.hex_aa.hex_e9.Thm_GlobalTheory_IotaDet_finrank_eig_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet
namespace GlobalTheory.IotaDet
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O →
    ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p →
    ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ]
      [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ] (N h : ℕ), h = Module.finrank ℤ_[p] Λ * N →
      ∀ (D : GlobalTheory.Sandwich.Datum ε h Λ) (τ : Λ →+* O),
        (∃! ι, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.IsIota C D τ N ι) ∧
          ∀ ι, GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps.IsIota C D τ N ι → Function.Bijective ι := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε Λ _ _ _ _ _ _ N h hh D τ
  classical
  have hτ : ∀ c : ℤ_[p], τ (algebraMap ℤ_[p] Λ c) = padicToO p O c := fun c => by
    have e := ringHom_padicInt_eq p O (τ.comp (algebraMap ℤ_[p] Λ))
    exact congrArg (fun f : ℤ_[p] →+* O => f c) e
  obtain ⟨hbH, haT, hsT, hsH⟩ := datum_equivariant p C v O hv ε hε h Λ D
  obtain ⟨hkb, hka⟩ := hodgeTate_exact p C v O hv ε hε h Λ D
  obtain ⟨a, P, hP⟩ := exists_projector p C v O hv Λ τ hτ
  have hPT := hP h (actT D) (by simp [actT]) (by intro x y; simp [actT, Matrix.map_mul])
    (by intro x y; simp [actT, Matrix.map_add]) hsT
  have hPH := hP h (actH D) (by simp [actH]) (by intro x y; simp [actH, Matrix.map_mul])
    (by intro x y; simp [actH, Matrix.map_add]) hsH
  have memE : ∀ (ρ : Λ → Matrix (Fin h) (Fin h) O) (u : Fin h → C), u ∈ eig C ρ τ ↔
      ∀ b, Matrix.toLin' ((ρ b).map (algebraMap O C)) u = algebraMap O C (τ b) • u := by
    intro ρ u; simp [eig, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  set V := eig C (actT D) τ with hVdef
  set W := eig C (actH D) τ with hWdef
  set Fc : Matrix (Fin h) (Fin h) C := D.F.map ((algebraMap O C).comp (fontaineTheta O p)) with hFc
  set Gc : Matrix (Fin h) (Fin h) C := D.G.map ((algebraMap O C).comp (fontaineTheta O p)) with hGc
  have hal : alC C D = Matrix.toLin' Fc := rfl
  have hbl : bC C D = Matrix.toLin' Gc := rfl
  have bmap : ∀ y ∈ W, bC C D y ∈ V := by
    intro y hy; rw [memE] at hy ⊢; intro b
    have e := congrArg (fun f => f y) (hbH b)
    simp only [LinearMap.comp_apply] at e
    rw [← e, hy b, map_smul]
  have amap : ∀ x ∈ V, alC C D x ∈ W := by
    intro x hx; rw [memE] at hx ⊢; intro b
    have e := congrArg (fun f => f x) (haT b)
    simp only [LinearMap.comp_apply] at e
    rw [← e, hx b, map_smul]
  have semi : ∀ (X M1 M2 : Matrix (Fin h) (Fin h) C), X * M1 = M2 * X →
      ∀ Q : Polynomial C, X * Polynomial.aeval M1 Q = Polynomial.aeval M2 Q * X := by
    intro X M1 M2 hX Q
    induction Q using Polynomial.induction_on' with
    | add q r hq hr => simp [mul_add, add_mul, hq, hr]
    | monomial n c =>
      have e : X * M1 ^ n = M2 ^ n * X := (SemiconjBy.pow_right hX n)
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        mul_smul_comm, e]
  set MT : Matrix (Fin h) (Fin h) C := (actT D a).map (algebraMap O C) with hMT
  set MH : Matrix (Fin h) (Fin h) C := (actH D a).map (algebraMap O C) with hMH
  have sG : Gc * MH = MT * Gc := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← hbl]; exact hbH a
  have sF : Fc * MT = MH * Fc := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← hal]; exact haT a
  have pG : ∀ w, bC C D (Matrix.toLin' (Polynomial.aeval MH P) w) =
      Matrix.toLin' (Polynomial.aeval MT P) (bC C D w) := by
    intro w
    have e := congrArg (fun M => Matrix.toLin' M w) (semi Gc MH MT sG P)
    simpa only [Matrix.toLin'_mul, LinearMap.comp_apply, hbl] using e
  have pF : ∀ w, alC C D (Matrix.toLin' (Polynomial.aeval MT P) w) =
      Matrix.toLin' (Polynomial.aeval MH P) (alC C D w) := by
    intro w
    have e := congrArg (fun M => Matrix.toLin' M w) (semi Fc MT MH sF P)
    simpa only [Matrix.toLin'_mul, LinearMap.comp_apply, hal] using e

  have c3 : ∀ y ∈ W, bC C D y = 0 → ∃ x ∈ V, alC C D x = y := by
    intro y hy hy0
    have : y ∈ LinearMap.range (alC C D) := by rw [← hkb]; exact hy0
    obtain ⟨x0, rfl⟩ := this
    exact ⟨_, (hPT x0).1, by rw [pF]; exact (hPH _).2 hy⟩
  have c5 : ∀ z ∈ V, z ∈ LinearMap.range (bC C D) → ∃ y ∈ W, bC C D y = z := by
    intro z hz hz'
    obtain ⟨w0, rfl⟩ := hz'
    exact ⟨_, (hPH w0).1, by rw [pG]; exact (hPT _).2 hz⟩
  let α : V →ₗ[C] W := (alC C D).restrict amap
  let β : W →ₗ[C] V := (bC C D).restrict bmap
  have h1 : LinearMap.ker α = LinearMap.range β := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hx' : alC C D x = 0 := by simpa [α, Subtype.ext_iff] using hx
      have : (x : Fin h → C) ∈ LinearMap.range (bC C D) := by rw [← hka]; exact hx'
      obtain ⟨y, hy, hyx⟩ := c5 x x.2 this
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      show alC C D (bC C D y) = 0
      have : bC C D y ∈ LinearMap.ker (alC C D) := by rw [hka]; exact ⟨y, rfl⟩
      exact this
  have h2 : LinearMap.ker β = LinearMap.range α := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hy
      have hy' : bC C D y = 0 := by simpa [β, Subtype.ext_iff] using hy
      obtain ⟨x, hx, hxy⟩ := c3 y y.2 hy'
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      show bC C D (alC C D x) = 0
      have : alC C D x ∈ LinearMap.ker (bC C D) := by rw [hkb]; exact ⟨x, rfl⟩
      exact this
  have hV : Module.finrank C V = N := finrank_eig_eq p C v O hv Λ N h hh D.ρT τ hτ
  have hrange : (LinearMap.range β).map V.subtype = LinearMap.range (bC C D) ⊓ V := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_inf, Submodule.subtype_apply]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨y, rfl⟩, (β y).2⟩
    · rintro ⟨hz, hzV⟩
      obtain ⟨y, hy, hyz⟩ := c5 z hzV hz
      exact ⟨⟨z, hzV⟩, ⟨⟨y, hy⟩, Subtype.ext hyz⟩, rfl⟩
  have ha : D.lieRank τ = Module.finrank C (LinearMap.range β) := by
    rw [lieRank_eq_finrank p C v O hv ε h Λ D τ, ← hrange, Submodule.finrank_map_subtype_eq]
  haveI : FiniteDimensional C W := inferInstance
  obtain ⟨hex, hbij⟩ := exists_unique_wedge_map C V W N hV α β h1 h2 (D.lieRank τ) ha
  have key : ∀ ι : ⋀[C]^N V →ₗ[C] ⋀[C]^N W, IsIota C D τ N ι ↔
      ∀ (x : Fin N → V) (y : Fin N → W),
        (∀ i : Fin N, (i : ℕ) < D.lieRank τ → x i = β (y i)) →
        (∀ i : Fin N, D.lieRank τ ≤ (i : ℕ) → y i = α (x i)) →
        ι (exteriorPower.ιMulti C N x) = exteriorPower.ιMulti C N y := by
    intro ι
    constructor
    · intro H x y e1 e2
      exact H x y (fun i hi => congrArg Subtype.val (e1 i hi)) (fun i hi => congrArg Subtype.val (e2 i hi))
    · intro H x y e1 e2
      exact H x y (fun i hi => Subtype.ext (e1 i hi)) (fun i hi => Subtype.ext (e2 i hi))
  obtain ⟨ι, hι, huniq⟩ := hex
  exact ⟨⟨ι, (key ι).2 hι, fun ι' h' => huniq ι' ((key ι').1 h')⟩, fun ι' h' => hbij ι' ((key ι').1 h')⟩
end GlobalTheory.IotaDet
