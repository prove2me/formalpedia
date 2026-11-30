-- Prove2me | Theorems.hex_29.hex_84.Thm_Formalism_MainNotions_flipOneThree_Pf_dual_bases
-- name    : Formalism.MainNotions.flipOneThree.Pf.dual_bases
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:59:21.93251+00:00
-- url     : https://prove2.me/theorems/29843615-88a8-5805-b577-66e65ccee124
-- title:
--   Pf: dual bases
-- statement:
--   The Pf construction uses the dual bases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TensorBoundOfOrderBound.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/TensorBoundOfOrderBound.lean#L17-L44

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {p n' : ℕ} (R : RS p n') {m : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.dual_bases (hD3 : DualHeightBasis) (lamO : Fin n' → Fin (m + 1) → ℤ) (hdom : IsDominant lamO)
    (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) :
    ∃ (r : Fin (dimV R.Kf lamO) → Vsp R.Kf lamO) (ρ : Fin (dimV R.Kf lamO) → Module.Dual R.Kf (Vsp R.Kf lamO)),
      (∀ a, r a ∈ Re p R.ι R.σ R.w 1 lamO e) ∧ (∀ a, ρ a ∈ Re' p R.ι R.σ R.w 1 lamO e) ∧
      ∀ a b, be p 1 lamO (r a) (ρ b) = if a = b then 1 else 0 := by sorry
