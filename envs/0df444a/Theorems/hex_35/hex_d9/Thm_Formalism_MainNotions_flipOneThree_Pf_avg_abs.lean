-- Prove2me | Theorems.hex_35.hex_d9.Thm_Formalism_MainNotions_flipOneThree_Pf_avg_abs
-- name    : Formalism.MainNotions.flipOneThree.Pf.avg_abs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:58:43.239162+00:00
-- url     : https://prove2.me/theorems/35d9352a-b79b-58c3-8cb3-0c92e1932c7d
-- title:
--   Pf: avg abs
-- statement:
--   The Pf construction uses the avg abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L80-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/DensityNumericalFacts.lean#L80-L160

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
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

theorem Formalism.MainNotions.flipOneThree.Pf.avg_abs {ι : Type} [Fintype ι] [DecidableEq ι] (SaP SbP Sa Sb : Finset ℕ) (J : ℕ)
    (kf kx : (ι → ℕ) → (ι → ℕ) → ℝ) (q : ℕ → ℕ → ℕ → ℝ) (hq : ∀ A B j, 0 ≤ q A B j) (hkf : ∀ A B, 0 ≤ kf A B)
    (hkey : ∀ A ∈ Fintype.piFinset (fun _ : ι => SaP), ∀ B ∈ Fintype.piFinset (fun _ : ι => SbP),
      ∑ j ∈ Fintype.piFinset (fun _ : ι => Finset.range (J + 1)),
        kf (fun s => A s - j s) (fun s => B s - j s) * ∏ s, q (A s) (B s) (j s) ≤ kx A B)
    (hsa : ∀ a ∈ Sa, ∀ j ≤ J, a + j ∈ SaP) (hsb : ∀ b ∈ Sb, ∀ j ≤ J, b + j ∈ SbP)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ al ∈ Sa, ∀ be ∈ Sb, δ ≤ ∑ j ∈ Finset.range (J + 1), q (al + j) (be + j) j)
    (hcard : (SaP.card : ℝ) ^ Fintype.card ι * (SbP.card : ℝ) ^ Fintype.card ι ≤
      2 * δ ^ Fintype.card ι * ((Sa.card : ℝ) ^ Fintype.card ι * (Sb.card : ℝ) ^ Fintype.card ι))
    (hpa : 0 < SaP.card) (hpb : 0 < SbP.card) :
    meanN Sa Sb kf ≤ 2 * meanN SaP SbP kx := by sorry
