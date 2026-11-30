-- Prove2me | Theorems.hex_2b.hex_ee.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_shift
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:58:38.05089+00:00
-- url     : https://prove2.me/theorems/2beeb4ed-b8a5-5f26-825b-c0775602e0e1
-- title:
--   alg: fp shift
-- statement:
--   The alg construction uses the fp shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L79-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L79-L124

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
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

theorem PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_shift (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)) (hH : ∀ a ∈ p.1, ψ (ξ ⬝ᵥ a) = 1)
    (hT : ∀ t ∈ p.2, t ∈ A) (htr : ∀ a ∈ A, ∃! t, t ∈ p.2 ∧ a - t ∈ p.1) (x : V)
    (hx : ∀ a ∈ p.1, π (colEl k m N h a) x = x) {y : Fin (m + 1) → k} (hy : y ∈ A) :
    fp ψ h π ξ p (π (colEl k m N h y) x) = ((ψ (ξ ⬝ᵥ y) : Circle) : ℂ) • fp ψ h π ξ p x := by sorry
