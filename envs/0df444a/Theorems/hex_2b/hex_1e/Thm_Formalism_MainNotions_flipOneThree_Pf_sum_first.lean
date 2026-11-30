-- Prove2me | Theorems.hex_2b.hex_1e.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_first
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_first
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:03:27.795136+00:00
-- url     : https://prove2.me/theorems/2b1e5c57-7235-5a45-99e0-2cb300fd4ea3
-- title:
--   Pf: sum first
-- statement:
--   The Pf construction uses the sum first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L105-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean#L105-L189

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
open Classical

theorem Formalism.MainNotions.flipOneThree.Pf.sum_first {ι : Type} [Fintype ι] [DecidableEq ι] (a ua lb ub c : ℕ) (kf : (ι → ℕ) → (ι → ℕ) → ℝ)
    (hkf : ∀ A B, 0 ≤ kf A B) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc a ua), ∑ B ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lb ub),
        (if (∀ s, a + c ≤ A s ∧ lb + c ≤ B s) then kf (fun s => A s - c) (fun s => B s - c) else 1) ≤
      (∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc a ua),
        ∑ B ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lb ub), kf A B) +
      (((Finset.Icc a ua).card : ℝ) ^ Fintype.card ι * ((Finset.Icc lb ub).card : ℝ) ^ Fintype.card ι -
        ((Finset.Icc (a + c) ua).card : ℝ) ^ Fintype.card ι * ((Finset.Icc (lb + c) ub).card : ℝ) ^ Fintype.card ι) := by sorry
