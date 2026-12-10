-- Prove2me | Theorems.hex_31.hex_3e.Thm_Formalism_MainNotions_Proposition5Numerics_twist_slice_coeff
-- name    : Formalism.MainNotions.Proposition5Numerics.twist_slice_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T04:53:02.247559+00:00
-- url     : https://prove2.me/theorems/313ece3e-1f4a-5899-951e-caa338d8c9e7
-- title:
--   Proposition5 Numerics: twist slice coeff
-- statement:
--   The Proposition5 Numerics construction uses the twist slice coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L97-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TwistSliceCoeff.lean#L97-L126

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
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
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
variable (LL : Letters ι) (S : Set ι) (j : Fin n)

theorem Formalism.MainNotions.Proposition5Numerics.twist_slice_coeff (hST : S ⊆ T) (M : ι × Fin n →₀ ℕ) (hM : M ∈ F.support.image (offT T))
    (m : ι × Fin n →₀ ℕ) (hm : m ∈ (twistSub LL S j (sliceT T F M)).support) :
    (twistSub LL S j F).coeff (m + M) = (twistSub LL S j (sliceT T F M)).coeff m := by sorry
