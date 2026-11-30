-- Prove2me | Theorems.hex_40.hex_ff.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_twist
-- name    : Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_twist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:48.076578+00:00
-- url     : https://prove2.me/theorems/40ffc5f4-8df2-5a5d-8170-143d58ebc82a
-- title:
--   Convolution Alt: cv twist
-- statement:
--   The Convolution Alt construction uses the cv twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L97-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L97-L113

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
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_twist (L : M →ₗ[R] M) (c : R) (hc : c ≠ 0) (f : PowerSeries R) (g : ℤ → M) (m : ℤ)
    (hg : ∀ k < m, g k = 0) (k : ℤ) :
    c ^ k • L (cv f g k) = cv (rescale c f) (fun k => c ^ k • L (g k)) k := by sorry
