-- Prove2me | Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_sum
-- name    : Formalism.MainNotions.Proposition5Numerics.IsMH.sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T20:41:37.165485+00:00
-- url     : https://prove2.me/theorems/09dd2989-f111-5e34-9c29-a59c33ff0ad8
-- title:
--   Is MH: sum
-- statement:
--   The Is MH construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L45-L51

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.IsMH.sum {α : Type*} (s : Finset α) (f : α → MvPolynomial (ι × Fin n) A) (δ : ι → ℕ)
    (h : ∀ x ∈ s, IsMH (f x) δ) : IsMH (∑ x ∈ s, f x) δ := by sorry
