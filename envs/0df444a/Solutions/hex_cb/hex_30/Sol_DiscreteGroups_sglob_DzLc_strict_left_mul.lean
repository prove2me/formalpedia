-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.strict_left_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:29:06.515891+00:00
-- url     : https://prove2.me/submissions/d05b429d-d29e-4d6f-ae4e-c6752e2531ee

import Mathlib
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_cd.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcPerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {F : Type} [Field F] {N : ℕ}
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution {b : Fin N → ℕ} {X Y : Matrix (Fin N) (Fin N) F}
    (hX : X.BlockTriangular b) (hY : GlobalTheory.FiniteGL.IsStrictBlock b Y) : GlobalTheory.FiniteGL.IsStrictBlock b (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases lt_or_ge (b l) (b i) with h | h
  · rw [hX h, zero_mul]
  · rw [hY l j (le_trans hij h), mul_zero]
end DiscreteGroups.sglob.DzLc
