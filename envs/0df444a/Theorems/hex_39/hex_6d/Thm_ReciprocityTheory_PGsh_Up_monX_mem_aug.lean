-- Prove2me | Theorems.hex_39.hex_6d.Thm_ReciprocityTheory_PGsh_Up_monX_mem_aug
-- name    : ReciprocityTheory.PGsh.Up.monX_mem_aug
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T17:19:57.880224+00:00
-- url     : https://prove2.me/theorems/396d8d8e-e6fa-457e-a9de-2384293c7eb3
-- title:
--   Up: mon X mem aug
-- statement:
--   The Up construction uses the mon X mem aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasLenLeOfSurj.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/HasLenLeOfSurj.lean#L96-L98

import Definitions.hex_56.hex_7e.Def_ReciprocityTheory_DualLattices_LiftMonomialDeterminantStatement
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_44.hex_2b.Def_ReciprocityTheory_DualLattices_IsLocalOfIntegers
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_c7.hex_43.Def_ReciprocityTheory_DualLattices_EigenLiftsFrobenius
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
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
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp} {U : UnramData p g v R O σ cp H}
  {X : Fin U.m → NNReal}

theorem ReciprocityTheory.PGsh.Up.monX_mem_aug (D : Lifts H U X) {α : Nb p g} (hα : α ≠ 0) :
    monX D α ∈ augIdeal H.AA.carrier := by sorry
