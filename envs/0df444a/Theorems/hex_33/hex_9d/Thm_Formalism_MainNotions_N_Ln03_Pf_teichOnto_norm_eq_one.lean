-- Prove2me | Theorems.hex_33.hex_9d.Thm_Formalism_MainNotions_N_Ln03_Pf_teichOnto_norm_eq_one
-- name    : Formalism.MainNotions.N.Ln03.Pf.teichOnto_norm_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:23:39.411057+00:00
-- url     : https://prove2.me/theorems/339d9bf4-2f9b-5b15-b986-6d097ec1a138
-- title:
--   Pf: teich Onto norm eq one
-- statement:
--   The Pf construction uses the teich Onto norm eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfTeichOnto.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfTeichOnto.lean#L15-L17

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Mathlib.NumberTheory.Padics.Hensel
import Definitions.hex_6b.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfTeichOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.MainNotions.N.Ln03 Polynomial

theorem Formalism.MainNotions.N.Ln03.Pf.teichOnto_norm_eq_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) :
    ‖x‖ = 1 := by sorry
