-- Prove2me | Theorems.hex_2c.hex_1d.Thm_Formalism_MainNotions_flipOneThree_Pf_LeAt_tr
-- name    : Formalism.MainNotions.flipOneThree.Pf.LeAt_tr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:14.948839+00:00
-- url     : https://prove2.me/theorems/2c1d233c-3f49-5e70-8a16-6b3bc8d76225
-- title:
--   Pf: Le At tr
-- statement:
--   The Pf construction uses the Le At tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L176-L180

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

theorem Formalism.MainNotions.flipOneThree.Pf.LeAt_tr (s : ℕ) {k : ℕ} (e : Edge R₁.W R₁.Qq k) :
    mapSub I.JO (LeAt p R₁.ι R₁.σ R₁.w s e) =
      LeAt p R₂.ι R₂.σ R₂.w s ⟨mapSub I.JW e.src, mapSub I.JW e.tgt⟩ := by sorry
