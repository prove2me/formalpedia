-- Prove2me | Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
-- name    : Formalism.L2.SG.Pf.unitaryCongruence.fmat_inv_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:19:48.61341+00:00
-- url     : https://prove2.me/theorems/0a8a2a84-39d3-5859-bbbe-188924d6da33
-- title:
--   unitary Congruence: fmat inv mul
-- statement:
--   The unitary Congruence construction uses the fmat inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LevelSubgroupCharacterUnitary.lean#L17-L18

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)

theorem Formalism.L2.SG.Pf.unitaryCongruence.fmat_inv_mul (x : I.Gf) : I.fmat x⁻¹ * I.fmat x = 1 := by sorry
