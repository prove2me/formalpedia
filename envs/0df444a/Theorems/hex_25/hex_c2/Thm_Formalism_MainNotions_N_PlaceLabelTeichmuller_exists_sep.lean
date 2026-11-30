-- Prove2me | Theorems.hex_25.hex_c2.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_exists_sep
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.exists_sep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:52:12.891317+00:00
-- url     : https://prove2.me/theorems/25c229d8-51d4-5e5f-a591-65e73a0ab0ca
-- title:
--   Place Label Teichmuller: exists sep
-- statement:
--   The Place Label Teichmuller construction uses the exists sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L30-L47

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions
variable {O K V X : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
    [FiniteDimensional K V] [DecidableEq X]
    (T : Subalgebra O (X → O)) (act : T →ₐ[O] (V →ₗ[K] V))
omit [IsPrincipalIdealRing O] [DecidableEq X]

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.exists_sep (hsep : ∀ x y : X, x ≠ y → ∃ t : T, (t : X → O) x ≠ (t : X → O) y) (π : X)
    (S : Finset X) (hπ : π ∉ S) :
    ∃ s : T, (∀ y ∈ S, (s : X → O) y = 0) ∧ (s : X → O) π ≠ 0 := by sorry
