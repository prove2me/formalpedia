-- Prove2me | Theorems.hex_30.hex_17.Thm_Formalism_MainNotions_N_Ln03_Pf_teichOnto_toZMod_eq_zero_iff
-- name    : Formalism.MainNotions.N.Ln03.Pf.teichOnto_toZMod_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:23:47.841568+00:00
-- url     : https://prove2.me/theorems/30179196-3869-5d17-95a0-94f4141db659
-- title:
--   Pf: teich Onto to ZMod eq zero iff
-- statement:
--   The Pf construction uses the teich Onto to ZMod eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfTeichOnto.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfTeichOnto.lean#L10-L13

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

theorem Formalism.MainNotions.N.Ln03.Pf.teichOnto_toZMod_eq_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by sorry
