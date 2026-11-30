-- Prove2me | Theorems.hex_09.hex_f8.Thm_PIW_MassDataColumns_idxCountStep_of_models
-- name    : PIW.MassDataColumns.idxCountStep_of_models
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:18:49.982947+00:00
-- url     : https://prove2.me/theorems/09f84406-71cc-5ae3-89dc-785cad31bb25
-- title:
--   Mass Data Columns: idx Count Step of models
-- statement:
--   The Mass Data Columns construction uses the idx Count Step of models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxCountStepOfModels.lean#L183-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxCountStepOfModels.lean#L183-L186

import Definitions.hex_f7.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HBlock
import Definitions.hex_64.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxDone
import Definitions.hex_14.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicReductionImage
import Definitions.hex_11.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GlRedEqOneIff
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_9d.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCountStepOfModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3
open scoped Matrix
variable {D : D7}

theorem PIW.MassDataColumns.idxCountStep_of_models
    (h : ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (_hK : X.LevelSubgroupCharacter) (u : D.what₂.Word),
      X.MeasTie hb → X.LevelSubgroupNormalized → ∀ p : TypX X, HModelU X hb u p) : IdxCountStep := by sorry
