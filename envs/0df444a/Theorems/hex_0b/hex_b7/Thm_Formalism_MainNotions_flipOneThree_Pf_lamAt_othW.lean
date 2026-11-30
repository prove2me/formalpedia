-- Prove2me | Theorems.hex_0b.hex_b7.Thm_Formalism_MainNotions_flipOneThree_Pf_lamAt_othW
-- name    : Formalism.MainNotions.flipOneThree.Pf.lamAt_othW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:11:19.88716+00:00
-- url     : https://prove2.me/theorems/0bb75de4-7aea-5dc4-88a3-4a28af85783c
-- title:
--   Pf: lam At oth W
-- statement:
--   The Pf construction uses the lam At oth W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OneMemDualWeyl.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OneMemDualWeyl.lean#L68-L71

import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.lamAt_othW {n' m : ℕ} (TT : Finset (Fin n')) (lam0 : Fin n' → Fin (m + 1) → ℤ) (s : Fin n') :
    lamAt (othW TT lam0) s = if s ∈ TT then 0 else lamAt lam0 s := by sorry
