-- Prove2me | Theorems.hex_3d.hex_f7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_coordZ_inr
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_coordZ_inr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:35:14.745128+00:00
-- url     : https://prove2.me/theorems/3df73c51-2019-455d-b170-350f72f0dfa4
-- title:
--   Pf: th coord Z inr
-- statement:
--   The Pf construction uses the th coord Z inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L92-L94

import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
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
open Formalism.InvariantFactorPaths.G7 (lamF altF)
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} {K' : Type} [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_coordZ_inr (B : OmBasis p n') (r : Fin (n' / 2)) (a : Fin r0) (b : Fin r1) :
    coordZ B K' 1 (Sum.inr (r, a, b)) = linK K' (B.om r) (Pod n') a b 0 := by sorry
