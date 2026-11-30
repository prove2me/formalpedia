-- Prove2me | Theorems.hex_46.hex_6a.Thm_PositivityTheory_RgUd_Form_U_Asm_diag_real
-- name    : PositivityTheory.RgUd.Form.U.Asm.diag_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:36:02.805251+00:00
-- url     : https://prove2.me/theorems/466aab19-0819-50f4-976c-6e9483d55ed5
-- title:
--   Asm: diag real
-- statement:
--   The Asm construction uses the diag real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/UnipBLeColFixOne.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/UnipBLeColFixOne.lean#L23-L24

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_48.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_UnipBLeColFixOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.RgUd.Form.U.Asm.diag_real {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : ∀ v w, B w v = starRingEnd ℂ (B v w)) (v : V) :
    (B v v).im = 0 := by sorry
