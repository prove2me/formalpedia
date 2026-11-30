-- Prove2me | Theorems.hex_12.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_dual_K
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_dual_K
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:05.080747+00:00
-- url     : https://prove2.me/theorems/12d5456d-cf1e-5929-ad1a-ba8945416061
-- title:
--   Pf: th dual K
-- statement:
--   The Pf construction uses the th dual K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L96-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TripleSumComm.lean#L96-L101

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

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_dual_K (hT2 : DualH p) (hev : Even n') (B : OmBasis p n') (a b : Fin n') (hab : a.val % 2 = b.val % 2) :
    ∑ r, Aw K' (B.omS r) a.val * Aw K' (B.om r) b.val = if a = b then 1 else 0 := by sorry
