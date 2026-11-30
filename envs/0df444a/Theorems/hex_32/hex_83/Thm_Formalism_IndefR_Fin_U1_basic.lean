-- Prove2me | Theorems.hex_32.hex_83.Thm_Formalism_IndefR_Fin_U1_basic
-- name    : Formalism.IndefR.Fin.U1.basic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:43:48.384433+00:00
-- url     : https://prove2.me/theorems/3283daf4-44ff-508d-ba8a-bdae90ae08ba
-- title:
--   U1: basic
-- statement:
--   The U1 construction uses the basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L137-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/NormNatCastLtOne.lean#L137-L179

import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_28.hex_5f.Def_ReciprocityTheory_AdeleApproximation_AdeleIntA
import Definitions.hex_ff.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_NormNatCastLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Fin.U1.basic (t : Set (AF F × AF F)) (ht : t ∈ 𝓝 ((1, 0) : AF F × AF F)) :
    ∃ ε : InfinitePlace F → ℝ, (∀ w, 0 < ε w) ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ a b : AF F,
      (∀ w, ‖a.1 w - 1‖ < ε w ∧ ‖b.1 w‖ < ε w) →
      (∀ v, ‖a.2 v - 1‖ ≤ ‖(N : v.adicCompletion F)‖ ∧ ‖b.2 v‖ ≤ ‖(N : v.adicCompletion F)‖) → (a, b) ∈ t := by sorry
