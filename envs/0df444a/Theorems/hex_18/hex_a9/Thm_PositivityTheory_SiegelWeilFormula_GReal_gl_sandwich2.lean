-- Prove2me | Theorems.hex_18.hex_a9.Thm_PositivityTheory_SiegelWeilFormula_GReal_gl_sandwich2
-- name    : PositivityTheory.SiegelWeilFormula.GReal.gl_sandwich2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:09:40.983777+00:00
-- url     : https://prove2.me/theorems/18a9b924-29fa-58c9-8ec2-73951892ddb8
-- title:
--   GReal: gl sandwich2
-- statement:
--   The GReal construction uses the gl sandwich2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/SecondCountableTens.lean#L173-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/SecondCountableTens.lean#L173-L179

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

theorem PositivityTheory.SiegelWeilFormula.GReal.gl_sandwich2 {n : ℕ} (A : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    A.1 * ((A⁻¹).1 * X * ((A⁻¹).1)ᴴ) * (A.1)ᴴ = X := by sorry
