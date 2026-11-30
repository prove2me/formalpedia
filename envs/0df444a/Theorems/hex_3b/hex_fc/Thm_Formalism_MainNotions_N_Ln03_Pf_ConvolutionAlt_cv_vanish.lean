-- Prove2me | Theorems.hex_3b.hex_fc.Thm_Formalism_MainNotions_N_Ln03_Pf_ConvolutionAlt_cv_vanish
-- name    : Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_vanish
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:53.824924+00:00
-- url     : https://prove2.me/theorems/3bfcc705-f4e6-5e0f-b1a3-02c3d12caf1d
-- title:
--   Convolution Alt: cv vanish
-- statement:
--   The Convolution Alt construction uses the cv vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CvZeroTerm.lean#L27-L32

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

theorem Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt.cv_vanish (f : PowerSeries R) (g : ℤ → M) (hg : ∀ k < 0, g k = 0) (N : ℕ)
    (hf : (X : PowerSeries R) ^ N ∣ f) (k : ℤ) (hk : k < N) : cv f g k = 0 := by sorry
