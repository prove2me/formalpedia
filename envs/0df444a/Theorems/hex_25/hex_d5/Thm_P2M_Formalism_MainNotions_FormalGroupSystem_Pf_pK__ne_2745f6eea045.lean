-- Prove2me | Theorems.hex_25.hex_d5.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045
-- name    : P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:51:55.60814+00:00
-- url     : https://prove2.me/theorems/25d52afb-2a3b-5a5a-8179-8921b209e5f2
-- title:
--   P2 M Formalism Main Notions Formal Group System Pf p K  ne 2745f6eea045: P2 M Formalism Main Notions Formal Group System Pf p K  ne 2745f6eea045
-- statement:
--   The P2 M Formalism Main Notions Formal Group System Pf p K  ne 2745f6eea045 construction uses the P2 M Formalism Main Notions Formal Group System Pf p K  ne 2745f6eea045 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NatCastInvMemRp.lean#L16-L20

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']

theorem P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045 : ((p : ℕ) : K') ≠ 0 := by sorry

alias «Formalism».«MainNotions».«FormalGroupSystem».«Pf».«pK'_ne» := P2M_Formalism_MainNotions_FormalGroupSystem_Pf_pK__ne_2745f6eea045
