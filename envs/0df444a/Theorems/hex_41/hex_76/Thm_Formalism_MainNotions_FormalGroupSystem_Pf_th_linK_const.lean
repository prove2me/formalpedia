-- Prove2me | Theorems.hex_41.hex_76.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_linK_const
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_linK_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:08.032382+00:00
-- url     : https://prove2.me/theorems/4176faa7-fabf-5c9f-8aeb-94e08caa642e
-- title:
--   Pf: th lin K const
-- statement:
--   The Pf construction uses the th lin K const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThLinKConst.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ThLinKConst.lean#L66-L68

import Definitions.hex_cd.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThPosSubPosAdd
import Definitions.hex_2a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ThLinKConst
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
variable {p : ℕ} [hp : Fact p.Prime] {n' r0 r1 : ℕ} (K' : Type) [Field K'] [Algebra (K0 p) K']
variable {K'} (vp : K')

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_linK_const (w : WW p) (P : Finset (Fin n')) (a : Fin r0) (b : Fin r1) :
    MvPowerSeries.constantCoeff (linK K' w P a b 0) = 0 := by sorry
