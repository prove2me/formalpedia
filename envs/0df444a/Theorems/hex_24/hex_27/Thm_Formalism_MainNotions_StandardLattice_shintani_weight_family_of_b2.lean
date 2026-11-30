-- Prove2me | Theorems.hex_24.hex_27.Thm_Formalism_MainNotions_StandardLattice_shintani_weight_family_of_b2
-- name    : Formalism.MainNotions.StandardLattice.shintani_weight_family_of_b2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:09:15.773669+00:00
-- url     : https://prove2.me/theorems/2427eedd-e6be-5cb7-bce3-8bf493880827
-- title:
--   Standard Lattice: shintani weight family of b2
-- statement:
--   The Standard Lattice construction uses the shintani weight family of b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L95-L100

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.StandardLattice.shintani_weight_family_of_b2 {eps : ℝ} (Fm : FamP eps) (h : UnusedSlot34.Conclusion₂)
    (hb2 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (σ : E →ₐ[F] E), GenusMassVolumes.IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E),
      GenusMassVolumes.IsHermND σ J → StandardLattice.SW1b2 F E σ M J) : StandardLattice.FamilyPartOne Fm := by sorry
