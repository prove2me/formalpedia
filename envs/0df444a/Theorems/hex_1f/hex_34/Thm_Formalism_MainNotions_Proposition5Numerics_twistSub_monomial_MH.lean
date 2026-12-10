-- Prove2me | Theorems.hex_1f.hex_34.Thm_Formalism_MainNotions_Proposition5Numerics_twistSub_monomial_MH
-- name    : Formalism.MainNotions.Proposition5Numerics.twistSub_monomial_MH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T21:01:21.317429+00:00
-- url     : https://prove2.me/theorems/1f34c726-89e6-5485-b43a-0e4a1db024e3
-- title:
--   Proposition5 Numerics: twist Sub monomial MH
-- statement:
--   The Proposition5 Numerics construction uses the twist Sub monomial MH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L96-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MemSupportSumMonomial.lean#L96-L110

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

theorem Formalism.MainNotions.Proposition5Numerics.twistSub_monomial_MH (u : ι × Fin n →₀ ℕ) :
    ∀ c : R, IsMH (twistSub LL S j (MvPolynomial.monomial u c)) (fun i => multideg u i) := by sorry
