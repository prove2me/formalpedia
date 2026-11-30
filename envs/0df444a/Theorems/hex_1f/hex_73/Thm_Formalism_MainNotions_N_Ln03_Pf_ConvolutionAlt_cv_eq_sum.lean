-- Prove2me | Theorems.hex_1f.hex_73.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_eq_sum
-- name    : Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:20:37.178882+00:00
-- url     : https://prove2.me/theorems/1f73fcbb-779f-4771-a59c-f5916fade313
-- title:
--   Convolution Alt: cv eq sum
-- statement:
--   The Convolution Alt construction uses the cv eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L13-L21

import Mathlib
import Definitions.hex_7f.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CvZeroTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
open PowerSeries
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_eq_sum (f : PowerSeries R) (g : ℤ → M) (m : ℤ) (hg : ∀ k < m, g k = 0) (k : ℤ) (N : ℕ)
    (hN : k - m < N) : cv f g k = ∑ j ∈ Finset.range N, coeff j f • g (k - j) := by sorry
