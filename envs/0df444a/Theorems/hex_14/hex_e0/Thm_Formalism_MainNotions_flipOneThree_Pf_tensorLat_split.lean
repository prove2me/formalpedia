-- Prove2me | Theorems.hex_14.hex_e0.Thm_Formalism_MainNotions_flipOneThree_Pf_tensorLat_split
-- name    : Formalism.MainNotions.flipOneThree.Pf.tensorLat_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:11:33.039375+00:00
-- url     : https://prove2.me/theorems/14e0213d-6974-5ede-9d41-60c487a78057
-- title:
--   Pf: tensor Lat split
-- statement:
--   The Pf construction uses the tensor Lat split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OneMemDualWeyl.lean#L45-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/OneMemDualWeyl.lean#L45-L55

import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_c0.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OneMemDualWeyl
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {S : Type*} [Fintype S] {k n : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.tensorLat_split (M N L : S → Submodule R (MvPolynomial (Fin k × Fin n) K))
    (h : ∀ s, ∀ F ∈ L s, ∃ F₁ ∈ M s, ∃ F₂ ∈ N s, F = F₁ * F₂) :
    tensorLat R K L ≤ Submodule.span R {x | ∃ P ∈ tensorLat R K M, ∃ Q ∈ tensorLat R K N, x = P * Q} := by sorry
