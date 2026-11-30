-- Prove2me | Theorems.hex_2c.hex_e1.Thm_PositivityTheory_RgUd_Form_U_Asm_twKer_derUnip_le
-- name    : PositivityTheory.RgUd.Form.U.Asm.twKer_derUnip_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:37:06.226893+00:00
-- url     : https://prove2.me/theorems/2ce197bb-80ec-5fa1-abc6-fc1bea93f4b6
-- title:
--   Asm: tw Ker der Unip le
-- statement:
--   The Asm construction uses the tw Ker der Unip le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/UnipBLeColFixOne.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/UnitaryHypotheses/UnipBLeColFixOne.lean#L58-L68

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_48.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_UnipBLeColFixOne
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Form.U.Asm.twKer_derUnip_le (ψ : AddChar k Circle) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) {a b x y : ℕ} (hab : b ≤ a) (hx : x < a) (hy : y < a) :
    twKer π (derUnip k N a) ((whitCharFrom k ψ N x).comp (Subgroup.inclusion (derUnip_le_unipB k N a))) ≤
      twKer π (derUnip k N b) ((whitCharFrom k ψ N y).comp (Subgroup.inclusion (derUnip_le_unipB k N b))) := by sorry
