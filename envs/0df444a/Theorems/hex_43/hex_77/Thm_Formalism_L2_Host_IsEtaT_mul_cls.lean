-- Prove2me | Theorems.hex_43.hex_77.Thm_Formalism_L2_Host_IsEtaT_mul_cls
-- name    : Formalism.L2.Host.IsEtaT.mul_cls
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:21:46.186147+00:00
-- url     : https://prove2.me/theorems/43779dec-eae7-563d-b363-ba66b6aca1b6
-- title:
--   Is Eta T: mul cls
-- statement:
--   The Is Eta T construction uses the mul cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharUniq.lean#L110-L111

import Definitions.hex_64.hex_85.Def_Formalism_LocalToGlobal_UnitaryNorms_CharHost
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}

theorem Formalism.L2.Host.IsEtaT.mul_cls {χ ξ : HChar H.E} (h : IsEtaT H χ) (hξ : IsClsF H ξ) : IsEtaT H (χ * ξ) := by sorry
