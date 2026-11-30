-- Prove2me | Theorems.hex_1e.hex_0c.Thm_Formalism_HC_ChebyshevInequalityOnWindows_chebyshevInequality_of_windowed
-- name    : Formalism.HC.ChebyshevInequalityOnWindows.chebyshevInequality_of_windowed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:04:37.045877+00:00
-- url     : https://prove2.me/theorems/1e0c6fd6-a6ba-5e4a-8982-cb75ba5b96dc
-- title:
--   Chebyshev Inequality On Windows: chebyshev Inequality of windowed
-- statement:
--   The Chebyshev Inequality On Windows construction uses the chebyshev Inequality of windowed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean#L107-L115

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC
variable {Fam : ℝ → Type 1} (core : ∀ {eps : ℝ}, Fam eps → FamCore eps)
  (Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop)
variable {TransportedAlt : Type} (P : ∀ {eps : ℝ}, Fam eps → TransportedAlt → Prop) (HypV : ∀ {eps : ℝ}, FamCore eps → Prop)
variable {core Tied P HypV}

theorem Formalism.HC.ChebyshevInequalityOnWindows.chebyshevInequality_of_windowed {Λ : Level} (h : ChebyshevInequalityOnWindows @core @Tied Λ)
    (hT : ∀ {eps : ℝ} (Fm : Fam eps), ∃ y : ℝ, ∀ x ≥ y, ∀ eD eL K cHH eK CL : ℝ, Tied Fm eD eL K cHH eK CL x → x ∈ (core Fm).Win) :
    ChebyshevInequalityForFamily @core @Tied Λ := by sorry
