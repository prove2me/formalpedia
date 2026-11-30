-- Prove2me | Theorems.hex_42.hex_09.Thm_ReciprocityTheory_PGsh_Up_comp_mem
-- name    : ReciprocityTheory.PGsh.Up.comp_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:10:06.004666+00:00
-- url     : https://prove2.me/theorems/4209e643-66b3-45af-8ead-c40124963b3d
-- title:
--   Up: comp mem
-- statement:
--   The Up construction uses the comp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsReductionOfCoordinateCombination.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ExistsReductionOfCoordinateCombination.lean#L32-L40

import Definitions.hex_15.hex_c4.Def_ReciprocityTheory_DualLattices_EmbeddingSeparatingGroupStatement
import Definitions.hex_71.hex_d0.Def_ReciprocityTheory_DualLattices_UnramifiedCokernelLengthOfLengthEigenLengthProduct
import Definitions.hex_38.hex_39.Def_ReciprocityTheory_DualLattices_ExistsReductionOfCoordinateCombination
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
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up
open ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R}

theorem ReciprocityTheory.PGsh.Up.comp_mem (H : HodgeTateDatum p g v R O σ cp) (a : O) {f : Nb p g → C} (hf : f ∈ H.AA.carrier) :
    (fun y => f (nbAct H a y)) ∈ H.AA.carrier := by sorry
