-- Prove2me | Theorems.hex_1c.hex_74.Thm_Formalism_MainNotions_TestSideCounting_tr_rowAct_inv
-- name    : Formalism.MainNotions.TestSideCounting.tr_rowAct_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:02.574138+00:00
-- url     : https://prove2.me/theorems/1c74563f-3c1c-5e1a-a5e1-f6057a3cfc7c
-- title:
--   Test Side Counting: tr row Act inv
-- statement:
--   The Test Side Counting construction uses the tr row Act inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4.lean#L40-L44

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_20.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model
variable {S : Type} [Fintype S] [DecidableEq S]

theorem Formalism.MainNotions.TestSideCounting.tr_rowAct_inv (K : Type) [Field K] {k n : ℕ} (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det)
    (x : MvPolynomial (Fin k × Fin n) K) : rowAct K g (rowAct K g⁻¹ x) = x := by sorry
