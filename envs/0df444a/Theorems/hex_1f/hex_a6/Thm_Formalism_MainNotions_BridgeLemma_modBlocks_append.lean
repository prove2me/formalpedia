-- Prove2me | Theorems.hex_1f.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_modBlocks_append
-- name    : Formalism.MainNotions.BridgeLemma.modBlocks_append
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:04:06.675134+00:00
-- url     : https://prove2.me/theorems/1fa6ab6d-3bd1-477f-9dee-27b580bcd17a
-- title:
--   Bridge Lemma: mod Blocks append
-- statement:
--   The Bridge Lemma construction uses the mod Blocks append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyPacketOfLocalModelsApprox.lean#L15-L31

import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
import Definitions.hex_40.hex_6d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfLocalModelsApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum Formalism.MainNotions.LocalModelPeriodLattices
open scoped nonZeroDivisors
variable {A B : Type} [Monoid B] (f : ℕ → ℕ → A → B)

theorem Formalism.MainNotions.BridgeLemma.modBlocks_append (t : A) (s : ℕ) : ∀ (l : List (A × ℕ)) (a : ℕ) (L : List (Bˣ × ℕ+)),
    modBlocks f a (l ++ [(t, s)]) = some L →
    ∃ (L0 : List (Bˣ × ℕ+)) (τ : Bˣ) (hs : 0 < s), (τ : B) = f (a + (l.map Prod.snd).sum) s t ∧
      L = L0 ++ [(τ, ⟨s, hs⟩)]
  := by sorry
