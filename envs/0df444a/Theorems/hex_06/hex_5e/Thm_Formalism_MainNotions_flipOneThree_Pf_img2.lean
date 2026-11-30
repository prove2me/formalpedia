-- Prove2me | Theorems.hex_06.hex_5e.Thm_Formalism_MainNotions_flipOneThree_Pf_img2
-- name    : Formalism.MainNotions.flipOneThree.Pf.img2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:34.970194+00:00
-- url     : https://prove2.me/theorems/065e537a-6a67-59d1-a386-235cccfb4ec9
-- title:
--   Pf: img2
-- statement:
--   The Pf construction uses the img2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsRingChange.lean#L160-L174

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.flipOneThree.Pf.img2 (s : ℕ) {k : ℕ} (L : Submodule R₁.W (Fin k → R₁.Qq)) :
    (fun (x : Fin k → R₁.Kf) i => I.JO.φF (x i)) ''
        ((fun v => (algebraMap R₁.O R₁.Kf R₁.w)⁻¹ • twistVec R₁.ι R₁.σ s ((p : R₁.W) • v)) ''
          (L : Set (Fin k → R₁.Qq))) =
      (fun v => (algebraMap R₂.O R₂.Kf R₂.w)⁻¹ • twistVec R₂.ι R₂.σ s ((p : R₂.W) • v)) ''
        (mapSub I.JW L : Set (Fin k → R₂.Qq)) := by sorry
