-- Prove2me | solution 1 for GlobalTheory.Chamber.rt_residue_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:31:57.053381+00:00
-- url     : https://prove2.me/submissions/c3a264af-d7c3-48d7-827e-2139f0e499aa

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonalStatement
import Definitions.hex_29.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramDetOptionFormulaStatement
import Definitions.hex_2f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantErase
import Theorems.hex_97.hex_6e.Thm_GlobalTheory_Chamber_gram_det_reindex
import Theorems.hex_69.hex_a6.Thm_GlobalTheory_T_gram_det_option_formula
import Theorems.hex_98.hex_ef.Thm_GlobalTheory_T_root_decompose_orthogonal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
namespace GlobalTheory.Chamber
theorem _root_.solution : ∀ {k : ℕ} {T : Finset (SV k)} {u : SV k} (s : Finset (SV k)), IsPar T → u ∈ T → s ⊆ T.erase u →
  ∀ x : A0 k, ⟪x, rt T u⟫_ℝ = 0 →
  √(Matrix.gram ℝ fun v : ↥(insert u s) => rt T v).det * ∏ v ∈ s, (⟪x, rt T v⟫_ℝ)⁻¹ =
    ‖rt T u‖ * √(Matrix.gram ℝ fun v : ↥s => rt (T.erase u) v).det * ∏ v ∈ s, (⟪x, rt (T.erase u) v⟫_ℝ)⁻¹ := by
  intro k T u s hT hu hs x hx
  have hmem : ∀ v ∈ s, v ∈ T ∧ v ≠ u := fun v hv => by
    have := hs hv; rw [Finset.mem_erase] at this; exact ⟨this.2, this.1⟩
  have hus : u ∉ s := fun h => (hmem u h).2 rfl

  have hex : ∀ v, ∃ κ : ℝ, 0 < κ ∧ ∃ t : ℝ, (v ∈ T ∧ v ≠ u →
      rt T v = κ • rt (T.erase u) v + t • rt T u ∧ ⟪rt (T.erase u) v, rt T u⟫_ℝ = 0) := by
    intro v
    by_cases h : v ∈ T ∧ v ≠ u
    · obtain ⟨κ, hκ, t, h1, h2⟩ := GlobalTheory.T.root_decompose_orthogonal hT hu h.1 h.2
      exact ⟨κ, hκ, t, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, one_pos, 0, fun h' => absurd h' h⟩
  choose κ hκ t ht using hex
  set S := T.erase u
  set w0 := rt T u
  have hrt : ∀ v ∈ s, rt T v = κ v • rt S v + t v • w0 := fun v hv => (ht v (hmem v hv)).1
  have horth : ∀ v ∈ s, ⟪rt S v, w0⟫_ℝ = 0 := fun v hv => (ht v (hmem v hv)).2

  have hdet : (Matrix.gram ℝ fun v : ↥(insert u s) => rt T v).det =
      ‖w0‖ ^ 2 * (∏ v ∈ s, κ v ^ 2) * (Matrix.gram ℝ fun v : ↥s => rt S v).det := by
    rw [← gram_det_reindex (optInsertEquiv u s hus) (fun v : ↥(insert u s) => rt T v)]
    have hf : ((fun v : ↥(insert u s) => rt T v) ∘ optInsertEquiv u s hus) =
        fun o : Option ↥s => o.elim w0 fun i => κ i • rt S i + t i • w0 := by
      funext o
      cases o with
      | none => rfl
      | some v => exact hrt v.1 v.2
    rw [hf, GlobalTheory.T.gram_det_option_formula w0 (fun i : ↥s => rt S i) (fun i => κ i) (fun i => t i) (fun i => horth i.1 i.2),
      Finset.prod_coe_sort s (fun v => κ v ^ 2)]
  have hκpos : 0 < ∏ v ∈ s, κ v := Finset.prod_pos fun v _ => hκ v
  have hsq : √(Matrix.gram ℝ fun v : ↥(insert u s) => rt T v).det =
      ‖w0‖ * (∏ v ∈ s, κ v) * √(Matrix.gram ℝ fun v : ↥s => rt S v).det := by
    rw [hdet, show ‖w0‖ ^ 2 * (∏ v ∈ s, κ v ^ 2) = (‖w0‖ * ∏ v ∈ s, κ v) ^ 2 by
      rw [mul_pow, Finset.prod_pow], Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

  have hinner : ∀ v ∈ s, ⟪x, rt T v⟫_ℝ = κ v * ⟪x, rt S v⟫_ℝ := by
    intro v hv
    rw [hrt v hv, inner_add_right, inner_smul_right, inner_smul_right, hx, mul_zero, add_zero]
  have hprod : ∏ v ∈ s, (⟪x, rt T v⟫_ℝ)⁻¹ = (∏ v ∈ s, κ v)⁻¹ * ∏ v ∈ s, (⟪x, rt S v⟫_ℝ)⁻¹ := by
    rw [Finset.prod_congr rfl fun v hv => by rw [hinner v hv, mul_inv], Finset.prod_mul_distrib,
      Finset.prod_inv_distrib]
  rw [hsq, hprod]
  have : (∏ v ∈ s, κ v) ≠ 0 := hκpos.ne'
  field_simp
end GlobalTheory.Chamber
