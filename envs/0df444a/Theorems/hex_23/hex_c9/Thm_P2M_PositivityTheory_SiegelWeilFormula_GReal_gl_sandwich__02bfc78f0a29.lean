-- Prove2me | Theorems.hex_23.hex_c9.Thm_P2M_PositivityTheory_SiegelWeilFormula_GReal_gl_sandwich__02bfc78f0a29
-- name    : P2M_PositivityTheory_SiegelWeilFormula_GReal_gl_sandwich__02bfc78f0a29
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:09:23.14467+00:00
-- url     : https://prove2.me/theorems/23c903d1-dfe8-539b-875e-7a8cfd23c6c3
-- title:
--   P2 M Positivity Theory Siegel Weil Formula GReal gl sandwich  02bfc78f0a29: P2 M Positivity Theory Siegel Weil Formula GReal gl sandwich  02bfc78f0a29
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula GReal gl sandwich  02bfc78f0a29 construction uses the P2 M Positivity Theory Siegel Weil Formula GReal gl sandwich  02bfc78f0a29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/SecondCountableTens.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/SecondCountableTens.lean#L110-L112

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Integr
import Definitions.hex_c2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilUnitaryConvergentOfSiegelWeilConvergen
import Definitions.hex_cb.hex_0a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_SecondCountableTens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_GReal_gl_sandwich__02bfc78f0a29 {m k : ℕ} (A : GL (Fin m) ℂ) (B : GL (Fin k) ℂ) (X : Matrix (Fin m) (Fin k) ℂ) :
    (A⁻¹).1 * (A.1 * X * (B⁻¹).1) * B.1 = X := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«GReal».«gl_sandwich'» := P2M_PositivityTheory_SiegelWeilFormula_GReal_gl_sandwich__02bfc78f0a29
