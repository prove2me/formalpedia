-- Prove2me | Theorems.hex_0e.hex_cf.Thm_P2M_Formalism_L2_G_bsH_orb__5136a6abd0a6
-- name    : P2M_Formalism_L2_G_bsH_orb__5136a6abd0a6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:57:42.590849+00:00
-- url     : https://prove2.me/theorems/0ecf564e-14a0-5fcc-b79e-5370f4ca3c3e
-- title:
--   P2 M Formalism L2 G bs H orb  5136a6abd0a6: P2 M Formalism L2 G bs H orb  5136a6abd0a6
-- statement:
--   The P2 M Formalism L2 G bs H orb  5136a6abd0a6 construction uses the P2 M Formalism L2 G bs H orb  5136a6abd0a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L91-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/ExistsPowOrbRep.lean#L91-L96

import Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_83.hex_13.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_ExistsPowOrbRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G

theorem P2M_Formalism_L2_G_bsH_orb__5136a6abd0a6 (φ : Formalism.HC.Frame) (h t : φ.A) : ∃ i : ℕ, i < addOrderOf h ∧ bsH φ h t + i • h = t := by sorry

alias «Formalism».«L2».«G».«bsH_orb'» := P2M_Formalism_L2_G_bsH_orb__5136a6abd0a6
