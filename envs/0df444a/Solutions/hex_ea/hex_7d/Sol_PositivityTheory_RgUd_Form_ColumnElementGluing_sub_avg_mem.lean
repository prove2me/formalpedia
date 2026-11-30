-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.sub_avg_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:14:00.089222+00:00
-- url     : https://prove2.me/submissions/5205dfaa-b8d2-4881-b1ac-d3a531208cca

import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Mathlib
import Definitions.hex_c9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixIntegralOfAddCharTraceDual
import Definitions.hex_5c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_SumTranslateTransversal
import Theorems.hex_86.hex_17.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_conj_circle_mul_self
import Theorems.hex_20.hex_66.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_avg_spec
import Theorems.hex_fb.hex_b4.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_lvlChar_colEl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir MeasureTheory
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
namespace PositivityTheory.RgUd.Form.ColumnElementGluing
theorem _root_.solution (hψ : Continuous ψ) (hπ : IsSmooth π) (A : AddSubgroup (Fin (m + 1) → k)) (hA : IsLat A) (v : V) :
    v - avg ψ h π (xi0 k m) A v ∈ twKer π (derUnip k N (m + 1)) (lvlChar k ψ N (m + 1)) := by
  obtain ⟨p, ⟨hMA, hMo, hMfix, hMchar, hT, hu⟩, hav⟩ := avg_spec ψ h π hψ hπ (xi0 k m) A hA v
  obtain ⟨t₀, ⟨ht₀, _⟩, _⟩ := hu 0 A.zero_mem
  have hc : (p.2.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ht₀)
  have hv : v = (p.2.card : ℂ)⁻¹ • ∑ t ∈ p.2, v := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hav, show v - _ = (p.2.card : ℂ)⁻¹ • ∑ t ∈ p.2, (v - starRingEnd ℂ ((ψ (xi0 k m ⬝ᵥ t) : Circle) : ℂ) •
      π (colEl k m N h t) v) from by rw [Finset.sum_sub_distrib, smul_sub, ← hv]]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => ?_)
  have hmem : π (colEl k m N h t) v - ((ψ (xi0 k m ⬝ᵥ t) : Circle) : ℂ) • v ∈
      twKer π (derUnip k N (m + 1)) (lvlChar k ψ N (m + 1)) := by
    have := Submodule.subset_span (R := ℂ)
      (s := {w | ∃ (n : derUnip k N (m + 1)) (u : V), w = π (n : GL (Fin N) k) u - ((lvlChar k ψ N (m + 1) n : ℂˣ) : ℂ) • u})
      ⟨⟨colEl k m N h t, colEl_mem_derUnip h t⟩, v, rfl⟩
    rw [lvlChar_colEl] at this
    exact this
  have e : v - starRingEnd ℂ ((ψ (xi0 k m ⬝ᵥ t) : Circle) : ℂ) • π (colEl k m N h t) v =
      (-starRingEnd ℂ ((ψ (xi0 k m ⬝ᵥ t) : Circle) : ℂ)) •
        (π (colEl k m N h t) v - ((ψ (xi0 k m ⬝ᵥ t) : Circle) : ℂ) • v) := by
    rw [smul_sub, smul_smul, neg_mul, conj_circle_mul_self, neg_smul, neg_smul, one_smul]
    abel
  rw [e]
  exact Submodule.smul_mem _ _ hmem
end PositivityTheory.RgUd.Form.ColumnElementGluing
