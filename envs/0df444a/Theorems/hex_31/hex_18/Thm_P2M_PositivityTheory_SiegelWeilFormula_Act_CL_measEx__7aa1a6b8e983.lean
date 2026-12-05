-- Prove2me | Theorems.hex_31.hex_18.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_CL_measEx__7aa1a6b8e983
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_CL_measEx__7aa1a6b8e983
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:34:01.68927+00:00
-- url     : https://prove2.me/theorems/3118d2fb-82a5-557b-af4d-8f7ce7a00864
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act CL meas Ex  7aa1a6b8e983: P2 M Positivity Theory Siegel Weil Formula Act CL meas Ex  7aa1a6b8e983
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act CL meas Ex  7aa1a6b8e983 construction uses the P2 M Positivity Theory Siegel Weil Formula Act CL meas Ex  7aa1a6b8e983 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/PiMapConst.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/PiMapConst.lean#L133-L137

import Definitions.hex_8c.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CtSplitOfParts
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_cc.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_PiMapConst
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_CL_measEx__7aa1a6b8e983 (k : ℕ) (bs : Module.Basis (Fin 2) F E) : ∃ κ : Measure ((Fin k → AE F E) × AF F), κ.IsAddHaarMeasure ∧
    ∀ r : GroundTheory.Global.IdeleGroup F, ∃ sc : ((Fin k → AE F E) × AF F) ≃ᵐ ((Fin k → AE F E) × AF F),
      (∀ c : (Fin k → AE F E) × AF F, sc c = ((fun j : Fin k => (r : AF F) • c.1 j), ((r : AF F) * (r : AF F)) • c.2)) ∧
      κ.map sc = ENNReal.ofReal (((GroundTheory.Global.IdeleGroup.ideleModule F r : ℝ))⁻¹ ^ (2 * k + 2)) • κ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«CL».«measEx'» := P2M_PositivityTheory_SiegelWeilFormula_Act_CL_measEx__7aa1a6b8e983
