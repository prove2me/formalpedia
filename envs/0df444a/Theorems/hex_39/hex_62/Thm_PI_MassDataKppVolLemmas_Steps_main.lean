-- Prove2me | Theorems.hex_39.hex_62.Thm_PI_MassDataKppVolLemmas_Steps_main
-- name    : PI.MassDataKppVolLemmas.Steps_main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:45:03.088545+00:00
-- url     : https://prove2.me/theorems/3962c50a-2729-5af6-854d-9ddd07d209b6
-- title:
--   Mass Data Kpp Vol Lemmas: Steps main
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Steps main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/MassDataKppVolOf.lean#L60-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/MassDataKppVolOf.lean#L60-L82

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped ENNReal
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem PI.MassDataKppVolLemmas.Steps_main (h1 : GlobIdx X hb) (h2 : LocIdx X hb) (h3 : LocPos X hb) (h4 : IdxProd X hb) :
    (X.measG.μGf (KfS X : Set (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J))).toReal /
        (∏ p : TypX X, (X.measG.μGv p.1 (Kv X.B.I.cm.sig X.B.I.J (lamS X) p.1)).toReal) *
        ∏ p : TypX X, (X.measG.μGv p.1 (compSet X.B.I.cm.sig X.B.I.J (levelUnitary X hb) p.1)).toReal =
      (X.measG.μGf (levelUnitary X hb)).toReal := by sorry
