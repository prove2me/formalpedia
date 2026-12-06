-- Prove2me | solution 1 for GlobalTheory.T.log_resolution_reindexed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:30:15.186428+00:00
-- url     : https://prove2.me/submissions/520a7707-6892-4407-9a29-4d6689fdfb41

import Mathlib
import Definitions.hex_a2.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexed
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Definitions.hex_ec.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogResolutionReindexedStatement
import Theorems.hex_56.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_exists_count
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_exists_local_section
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_imageZ_eq
import Theorems.hex_7f.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_not_mem_mcPts_top
import Theorems.hex_96.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_sameOrbit_restr
import Theorems.hex_9b.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Chg_isBlockMap_blkV
import Theorems.hex_a3.hex_32.Thm_GlobalTheory_T_log_resolution_compatible_pullback
import Theorems.hex_19.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_eval_map_rename__149aa69228a4
import Theorems.hex_fd.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_holoMap_id__e0ce5d1d9d2e
import Theorems.hex_b7.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_mul__65f46f5d130b
import Theorems.hex_17.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_isMultiHomog_rename__51c612259e66
import Theorems.hex_2e.hex_69.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_sameOrbit_symm__d815d1057db1
import Theorems.hex_12.hex_3c.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_DegBlock_sameOrbit_trans__c8562bf4ffca
import Theorems.hex_8f.hex_39.Thm_ReciprocityTheory_AnForm_M_isDegreeOff_id
import Theorems.hex_53.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_eval_smul_homog
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
open MvPolynomial GroundTheory.Heights₂.Heights.Inter
open scoped Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
variable {K₀ K : Type} [Fintype K₀] [Fintype K] {J₀ : K₀ → Type} {J : K → Type} [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)]
theorem isDegreeOff_of_block : ∀ (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [CharZero Ω] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (D d : ℕ) (R₀ : AnLogRes (mCoordIdeal y₀) ⊤ D) (R : AnLogRes (mCoordIdeal y) ⊤ D) (h : R.X → R₀.X), Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → IsArithVar (mCoordIdeal y₀) (D + 1) → IsArithVar (mCoordIdeal y) (D + 1) → Birational y₀ → Birational y → HoloMap R.A R₀.A h → (∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (blkV bk bx p))) → (letI := i.toAlgebra; Module.finrank Ω₀ Ω = d) → 0 < d → ∃ br : Set R₀.X, IsDegreeOff R₀.A R.A h d br := by
  intro K₀ K _ _ J₀ J _ _ Ω₀ Ω _ _ _ y₀ y bk bx i D d R₀ R h hbk hy hA₀ hA hB₀ hB hh hlift hfin hd
  have hv : IsBlockMap bk (blkV bk bx) := isBlockMap_blkV bx hbk
  have hprime : (mCoordIdeal y₀).IsPrime := hA₀.2.1.1
  have himg := imageZ_eq i bx hbk hy
  obtain ⟨G₁, a₁, hG₁, hG₁n, hcount⟩ := exists_count y₀ y bk bx i D d hbk hy hA₀ hA hB₀ hB hfin hd
  obtain ⟨G₂, a₂, hG₂, hG₂n, hloc⟩ := exists_local_section y₀ y bk bx i d hy hprime hB₀ hfin hd
  have hGn : G₁ * G₂ ∉ mCoordIdeal y₀ := fun hm => (hprime.mem_or_mem hm).elim hG₁n hG₂n
  have hGh : IsMultiHomog (G₁ * G₂) (a₁ + a₂) := isMultiHomog_mul' hG₁ hG₂
  have hev : ∀ w : (Σ k, J₀ k) → ℂ, eval w (map (Int.castRingHom ℂ) (G₁ * G₂)) ≠ 0 →
      eval w (map (Int.castRingHom ℂ) G₁) ≠ 0 ∧ eval w (map (Int.castRingHom ℂ) G₂) ≠ 0 := by
    intro w hw
    simp only [map_mul] at hw
    exact ⟨fun h => hw (by rw [h]; simp), fun h => hw (by rw [h]; simp)⟩
  have hrn : rename (blkV bk bx) (G₁ * G₂) ∉ mCoordIdeal y := fun hm =>
    hGn (himg ▸ (show G₁ * G₂ ∈ imageZ (blkV bk bx) (mCoordIdeal y) from hm))
  refine ⟨_, GlobalTheory.T.log_resolution_compatible_pullback K₀ J₀ K J (mCoordIdeal y₀) ⊤ (mCoordIdeal y) ⊤ D R₀.X R₀.A R₀ id R h
    (fun z w => SameOrbit (fun p => z (blkV bk bx p)) w) (G₁ * G₂) (rename (blkV bk bx) (G₁ * G₂)) (a₁ + a₂)
    (Function.extend bk (a₁ + a₂) 0) d rfl hA₀ hA (holoMap_id' R₀.A) (isDegreeOff_id R₀.A) hh hGh hGn
    (isMultiHomog_rename' hv hGh) hrn
    (fun z z₁ w w₁ hr h1 h2 => sameOrbit_trans' (sameOrbit_restr bx h1)
      (sameOrbit_trans' hr (sameOrbit_symm' h2))) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro x x₀ e
    have e' : x₀ = h x := e
    subst e'
    exact sameOrbit_symm' (hlift x)
  · intro x x₀ hr
    exact R₀.inj x₀ (h x) (not_mem_mcPts_top _) (sameOrbit_trans' (sameOrbit_symm' hr) (sameOrbit_symm' (hlift x)))
  · intro w hw h0
    exact hcount w hw (hev w h0).1
  · intro z hz hzJ
    exact absurd hzJ (not_mem_mcPts_top z)
  · intro z hz w hw hr h0
    rw [eval_map_rename']
    obtain ⟨c, hc, e⟩ := hr
    rw [e, ReciprocityTheory.ChartRestriction.G.Geo.eval_smul_homog _ _ hGh, h0, mul_zero]
  · intro z hz w₀ hw₀ hr h0
    exact hloc z hz w₀ hw₀ hr (hev w₀ h0).2
end GlobalTheory.CompanionTheory.Ar.Chg.DegBlock
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
set_option maxHeartbeats 1000000
theorem solution : ∀ (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] [CharZero Ω] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (D d : ℕ) (R₀ : AnLogRes (mCoordIdeal y₀) ⊤ D) (R : AnLogRes (mCoordIdeal y) ⊤ D) (h : R.X → R₀.X), Function.Injective bk → (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → IsArithVar (mCoordIdeal y₀) (D + 1) → IsArithVar (mCoordIdeal y) (D + 1) → Birational y₀ → Birational y → HoloMap R.A R₀.A h → (∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (blkV bk bx p))) → (letI := i.toAlgebra; Module.finrank Ω₀ Ω = d) → 0 < d → ∃ br : Set R₀.X, IsDegreeOff R₀.A R.A h d br := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block | exact GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block | (intros; apply GlobalTheory.CompanionTheory.Ar.Chg.DegBlock.isDegreeOff_of_block <;> assumption)
