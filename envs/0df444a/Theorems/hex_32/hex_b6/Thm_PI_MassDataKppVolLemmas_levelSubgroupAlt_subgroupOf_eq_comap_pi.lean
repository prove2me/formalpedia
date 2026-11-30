-- Prove2me | Theorems.hex_32.hex_b6.Thm_PI_MassDataKppVolLemmas_levelSubgroupAlt_subgroupOf_eq_comap_pi
-- name    : PI.MassDataKppVolLemmas.levelSubgroupAlt_subgroupOf_eq_comap_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:39:58.24504+00:00
-- url     : https://prove2.me/theorems/32b689a5-042d-585b-a6c3-71a0f2a913dc
-- title:
--   Mass Data Kpp Vol Lemmas: level Subgroup Alt subgroup Of eq comap pi
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the level Subgroup Alt subgroup Of eq comap pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean#L107-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/IdxProd.lean#L107-L127

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_11.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocKMem
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
import Definitions.hex_a3.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CstNatCastApply
import Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
import Definitions.hex_2f.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxProd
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
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
  Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open Formalism.MainNotions.S (AutInst)
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem PI.MassDataKppVolLemmas.levelSubgroupAlt_subgroupOf_eq_comap_pi (hK : X.LevelSubgroupCharacter) (hL : X.LevelSubgroupNormalized) :
    (levelSubgroupOfCharacter X hK).subgroupOf (KsetSub X.B.I) =
      (Subgroup.pi Set.univ fun p => (KppvS X hb p).subgroupOf (KvS X p)).comap (phiK X hb) := by sorry
