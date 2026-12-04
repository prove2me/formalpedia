-- Prove2me | Theorems.hex_00.hex_82.Thm_Formalism_L2_Ker_hk_sq
-- name    : Formalism.L2.Ker.hk_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:27:18.182138+00:00
-- url     : https://prove2.me/theorems/008258a7-21a4-5c1f-b0df-eed718639ea9
-- title:
--   Ker: hk sq
-- statement:
--   The Ker construction uses the hk sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HeckeCharacterCompatibleSystem.lean#L177-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HeckeCharacterCompatibleSystem.lean#L177-L184

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Host

theorem Formalism.L2.Ker.hk_sq (w : ℂ) (hw : w ≠ 0) : (w / ((‖w‖ : ℝ) : ℂ)) ^ 2 = w / (starRingEnd ℂ) w := by sorry
