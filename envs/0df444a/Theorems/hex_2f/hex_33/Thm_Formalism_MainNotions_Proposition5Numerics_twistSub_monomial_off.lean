-- Prove2me | Theorems.hex_2f.hex_33.Thm_Formalism_MainNotions_Proposition5Numerics_twistSub_monomial_off
-- name    : Formalism.MainNotions.Proposition5Numerics.twistSub_monomial_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T21:04:27.310692+00:00
-- url     : https://prove2.me/theorems/2f338733-48fa-51cd-b886-52a46a87e21d
-- title:
--   Proposition5 Numerics: twist Sub monomial off
-- statement:
--   The Proposition5 Numerics construction uses the twist Sub monomial off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L118-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L118-L125

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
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
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)

theorem Formalism.MainNotions.Proposition5Numerics.twistSub_monomial_off (M : ι × Fin n →₀ ℕ) (h : ∀ v ∈ M.support, v.1 ∉ S) :
    twistSub (R := R) LL S j (MvPolynomial.monomial M 1) = MvPolynomial.monomial M 1 := by sorry
