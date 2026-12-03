-- Prove2me | Theorems.hex_2e.hex_f5.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_mir_mulVec_mulVec_inv
-- name    : PositivityTheory.RgUd.Form.LeviSmoothness.mir.mulVec_mulVec_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T02:33:51.315215+00:00
-- url     : https://prove2.me/theorems/2ef5bbf9-fd99-58b9-a61b-791d51e47d96
-- title:
--   mir: mul Vec mul Vec inv
-- statement:
--   The mir construction uses the mul Vec mul Vec inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/MirabolicVectors/ContinuousMulVec.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/SelfAdjointForms/MirabolicVectors/ContinuousMulVec.lean#L21-L23

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_ae.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexLatticeEqHaarDetStatement
import Definitions.hex_d7.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_MirabolicVectors_ContinuousMulVec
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
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.mir
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.LeviSmoothness.mir.mulVec_mulVec_inv {n : ℕ} (g : GL (Fin n) k) (x : Fin n → k) :
    (g : Matrix (Fin n) (Fin n) k) *ᵥ (((g⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) *ᵥ x) = x := by sorry
