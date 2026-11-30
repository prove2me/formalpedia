-- Prove2me | Theorems.hex_42.hex_69.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_eigen
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_eigen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:05:08.053931+00:00
-- url     : https://prove2.me/theorems/426949f3-3fbd-447c-8769-0e4c9075c1d9
-- title:
--   alg: fp eigen
-- statement:
--   The alg construction uses the fp eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L126-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/ColumnAlgebra/PiColElAdd.lean#L126-L131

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

theorem PositivityTheory.RgUd.Form.LeviSmoothness.alg.fp_eigen (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} {x : V}
    {p : AddSubgroup (Fin (m + 1) → k) × Finset (Fin (m + 1) → k)} (hp : AvgData ψ h π ξ A x p)
    {y : Fin (m + 1) → k} (hy : y ∈ A) :
    π (colEl k m N h y) (fp ψ h π ξ p x) = ((ψ (ξ ⬝ᵥ y) : Circle) : ℂ) • fp ψ h π ξ p x := by sorry
