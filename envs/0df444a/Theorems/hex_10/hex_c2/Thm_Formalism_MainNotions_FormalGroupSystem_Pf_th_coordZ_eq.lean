-- Prove2me | Theorems.hex_10.hex_c2.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZ_eq
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_coordZ_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:34:27.795445+00:00
-- url     : https://prove2.me/theorems/10c26fbd-295c-4fe2-b05b-f80b45eef7c4
-- title:
--   Pf: th coord Z eq
-- statement:
--   The Pf construction uses the th coord Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/DworkExponentialRestrictions.lean#L59-L63

import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_coordZ_eq {n' r0 r1 : ℕ} (B : OmBasis p n') (K' : Type) [Field K'] [Algebra (K0 p) K'] (vp : K') :
    coordZ (r0 := r0) (r1 := r1) B K' vp = fun x => MvPowerSeries.C vp * coordZ B K' 1 x := by sorry
