-- Prove2me | Theorems.hex_37.hex_63.Thm_Formalism_MainNotions_flipOneThree_Pf_Hten_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.Hten_tr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:12:27.742624+00:00
-- url     : https://prove2.me/theorems/37635096-71d2-49a6-b76c-1d1d19dfc33e
-- title:
--   Pf: Hten tr
-- statement:
--   The Pf construction uses the Hten tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L182-L186

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)

theorem Formalism.MainNotions.flipOneThree.Pf.Hten_tr {m : ℕ} (lam0 : Fin n' → Fin (m + 1) → ℤ) (Λ : Fin n' → Submodule R₁.O (Fin (m + 1) → R₁.Kf))
    (P : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) R₁.Kf) (hP : P ∈ Hten R₁.O lam0 Λ) :
    I.JO.pm P ∈ Hten R₂.O lam0 (fun s => mapSub I.JO (Λ s)) := by sorry
