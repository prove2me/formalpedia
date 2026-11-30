-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_proof_a8bf70139b95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:41:49.728552+00:00
-- url     : https://prove2.me/submissions/831fb0d5-5f93-4dc1-bfc6-9d600eab3777

import Mathlib
import Definitions.hex_fb.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalNef
import Definitions.hex_57.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_ModelSt
import Definitions.hex_00.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalNef
import Theorems.hex_b3.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_genIdeal_eq_65dfd2d0e700
import Theorems.hex_60.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_isMultiHomogIdeal_genIdeal_f83e6f773fa4
import Theorems.hex_43.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_coord_ne_zero_of_not_mem_7111526e5e72
import Theorems.hex_11.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_ne_zero_mem_secOver_617e60c661e8
import Theorems.hex_88.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_exists_nat_mul_mem_chartLat_10b6c1c84b2e
import Theorems.hex_3f.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_mul_prod_mem_chartLat_75b049e1bc96
import Theorems.hex_cd.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalNef_birational_of_scaled_b6f680506a4b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
set_option linter.unusedSectionVars false
open LiftBirationalNef
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace LiftBirationalNef
theorem _root_.solution (hK : KleimanSchemeAmple.Statement) (hB : KH.GlobalSectionsComparisonStatement) :
    LiftBirationalNef.Statement := by
  intro K _ ι _ Ω _ _ y D α b a₀ I hI hV hbir hnef hb ha
  classical
  let _ : LinearOrder K := LinearOrder.lift' _ (Fintype.equivFin K).injective
  let _ : ∀ k, LinearOrder (ι k) := fun k => LinearOrder.lift' _ (Fintype.equivFin (ι k)).injective
  have hgen := genIdeal_eq y
  have hhom : IsMultiHomogIdeal (KH.mIdealOver ℚ y) := hgen ▸ isMultiHomogIdeal_genIdeal hV.2.1.2.1
  have hnef' : KH.NefOnF I (KH.mIdealOver ℚ y) α := hgen ▸ hnef
  obtain ⟨c₁, hc₁⟩ := (hK ℚ K ι I (KH.mIdealOver ℚ y) α b a₀ hI hhom hnef' hb ha).2 (fun _ => -1)
  have hrel := hV.2.1.2.2
  let c₀ : ∀ k, ι k := fun k => (hrel k).choose
  have hc₀ : ∀ k, y ⟨k, c₀ k⟩ ≠ 0 := fun k => coord_ne_zero_of_not_mem (hrel k).choose_spec
  refine ⟨1, c₁, le_rfl, fun t ht => ?_⟩
  obtain ⟨s, hs, hs0⟩ := exists_ne_zero_mem_secOver hB y c₀ hc₀ _ (hc₁ t ht)
  obtain ⟨m, hm, hms⟩ := exists_nat_mul_mem_chartLat hs
  have hs' : (m : Ω) * s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hs0
  let eqv := Fintype.equivFin (∀ k, ι k)
  refine ⟨Fintype.card (∀ k, ι k), fun j => (m : Ω) * s * ∏ k, y ⟨k, eqv.symm j k⟩, fun j => ?_, ?_⟩
  · rw [mul_one]
    exact mul_prod_mem_chartLat hms _
  · have hlam : ∀ k, (m : Ω) * s * ∏ k' ∈ Finset.univ.erase k, y ⟨k', c₀ k'⟩ ≠ 0 := fun k =>
      mul_ne_zero hs' (Finset.prod_ne_zero_iff.mpr fun k' _ => hc₀ k')
    have hx : ∀ p : Σ k, ι k, (m : Ω) * s * ∏ k, y ⟨k, eqv.symm (eqv (Function.update c₀ p.1 p.2)) k⟩ =
        (m : Ω) * s * (∏ k' ∈ Finset.univ.erase p.1, y ⟨k', c₀ k'⟩) * y p := by
      rintro ⟨k, i⟩
      rw [Equiv.symm_apply_apply]
      have h1 : ∏ k', y ⟨k', Function.update c₀ k i k'⟩ =
          (∏ k' ∈ Finset.univ.erase k, y ⟨k', c₀ k'⟩) * y ⟨k, i⟩ := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun k' hk' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
      show (m : Ω) * s * ∏ k', y ⟨k', Function.update c₀ k i k'⟩ =
        (m : Ω) * s * (∏ k' ∈ Finset.univ.erase k, y ⟨k', c₀ k'⟩) * y ⟨k, i⟩
      rw [h1]
      ring
    exact birational_of_scaled (κ := Fin (Fintype.card (∀ k, ι k))) hbir
      (fun j => (m : Ω) * s * ∏ k, y ⟨k, eqv.symm j k⟩) (fun p => eqv (Function.update c₀ p.1 p.2))
      (fun k => (m : Ω) * s * ∏ k' ∈ Finset.univ.erase k, y ⟨k', c₀ k'⟩) hlam hx
end LiftBirationalNef
end GroundTheory.Heights₂.Heights.HilbertSamuel
