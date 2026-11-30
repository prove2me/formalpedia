-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_fp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:32.045491+00:00
-- url     : https://prove2.me/submissions/dcaed8da-a285-4948-83a5-6c6d38cd4dd6

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_35.hex_dd.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_smul
import Theorems.hex_89.hex_65.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_sum
import Theorems.hex_39.hex_a1.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_collapse
import Theorems.hex_2b.hex_ee.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.alg
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable {ψ h π}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.alg
theorem _root_.solution (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (p q : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)) (hp : ∀ t ∈ p.2, t ∈ A) (hcp : 0 < p.2.card)
    (hH : ∀ a ∈ q.1, ψ (ξ ⬝ᵥ a) = 1) (hT : ∀ t ∈ q.2, t ∈ A) (htr : ∀ a ∈ A, ∃! t, t ∈ q.2 ∧ a - t ∈ q.1) (x : V)
    (hx : ∀ a ∈ q.1, π (colEl k m N h a) x = x) : fp ψ h π ξ q (fp ψ h π ξ p x) = fp ψ h π ξ q x := by
  have e : fp ψ h π ξ p x = ((p.2.card : ℂ)⁻¹) •
      ∑ t ∈ p.2, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) x := rfl
  rw [e, fp_smul, fp_sum]
  rw [Finset.sum_congr rfl fun t ht => by rw [fp_shift ξ q hH hT htr x hx (hp t ht)]]
  exact collapse p.2 hcp (fun t => ψ (ξ ⬝ᵥ t)) _
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
