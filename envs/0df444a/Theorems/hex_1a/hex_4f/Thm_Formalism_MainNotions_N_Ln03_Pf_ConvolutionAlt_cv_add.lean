-- Prove2me | Theorems.hex_1a.hex_4f.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_add
-- name    : Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:39.76194+00:00
-- url     : https://prove2.me/theorems/1a4f2a08-2c96-4b83-9ba5-2a8765653752
-- title:
--   Convolution Alt: cv add
-- statement:
--   The Convolution Alt construction uses the cv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L39-L47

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

theorem Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_add (f : PowerSeries R) (g g' : ℤ → M) (m : ℤ) (hg : ∀ k < m, g k = 0)
    (hg' : ∀ k < m, g' k = 0) (k : ℤ) : cv f (g + g') k = cv f g k + cv f g' k := by sorry
