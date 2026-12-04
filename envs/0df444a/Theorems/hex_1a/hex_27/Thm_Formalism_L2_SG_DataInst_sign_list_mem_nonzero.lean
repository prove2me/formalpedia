-- Prove2me | Theorems.hex_1a.hex_27.Thm_Formalism_L2_SG_DataInst_sign_list_mem_nonzero
-- name    : Formalism.L2.SG.DataInst.sign_list_mem_nonzero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:05.797251+00:00
-- url     : https://prove2.me/theorems/1a27985d-41bf-55de-98b6-62d205d4581e
-- title:
--   Data Inst: sign list mem nonzero
-- statement:
--   The Data Inst construction uses the sign list mem nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/DataInst.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/DataInst.lean#L31-L37

import Mathlib
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_f7.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_PtEquivApply
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_69.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Corank
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataInst
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.DataInst.sign_list_mem_nonzero {K : Type} [Field K] (r : ℕ) : ∀ (b : ℕ) (x : TB.Pt K),
    (∀ c ∈ signAux r b x, 1 ≤ c.1 ∧ c.2 ≠ 0) ↔ (∀ c ∈ x, 1 ≤ c.1 ∧ c.2 ≠ 0)
  := by sorry
