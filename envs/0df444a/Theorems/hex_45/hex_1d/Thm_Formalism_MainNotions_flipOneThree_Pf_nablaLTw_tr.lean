-- Prove2me | Theorems.hex_45.hex_1d.Thm_Formalism_MainNotions_flipOneThree_Pf_nablaLTw_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.nablaLTw_tr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:02:03.667133+00:00
-- url     : https://prove2.me/theorems/451d3087-b3df-539f-befd-d8425162e60a
-- title:
--   Pf: nabla LTw tr
-- statement:
--   The Pf construction uses the nabla LTw tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L36-L44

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
variable {O₁ K₁ O₂ K₂ : Type} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂]
  (J : Iso2 O₁ K₁ O₂ K₂)

theorem Formalism.MainNotions.flipOneThree.Pf.nablaLTw_tr (m : ℕ) (lam : Fin (m + 1) → ℤ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K₁)
    (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) K₁) (hF : F ∈ nablaLTw O₁ K₁ m lam g) :
    J.pm F ∈ nablaLTw O₂ K₂ m lam (g.map J.φF) := by sorry
