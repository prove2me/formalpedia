-- Prove2me | Theorems.hex_23.hex_32.Thm_ReciprocityTheory_PGsh_Up_involutionPerm_apply_zero
-- name    : ReciprocityTheory.PGsh.Up.involutionPerm_apply_zero
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:19:51.0698+00:00
-- url     : https://prove2.me/theorems/23329687-dbbb-4bbb-be6c-80b5cd20b6e7
-- title:
--   Up: involution Perm apply zero
-- statement:
--   The Up construction uses the involution Perm apply zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/InvolutionPermApplyZero.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/InvolutionPermApplyZero.lean#L74-L77

import Definitions.hex_eb.hex_4d.Def_ReciprocityTheory_DualLattices_MatEquivApply
import Definitions.hex_59.hex_b1.Def_ReciprocityTheory_DualLattices_CokernelLengthComparisonOf
import Definitions.hex_03.hex_e5.Def_ReciprocityTheory_DualLattices_StdJForm
import Definitions.hex_47.hex_76.Def_ReciprocityTheory_DualLattices_InvolutionPermApplyZero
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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p] O] {σ : O ≃ₐ[ℤ_[p]] O}

theorem ReciprocityTheory.PGsh.Up.involutionPerm_apply_zero {m : ℕ} (e : Fin m → O) (π : Equiv.Perm (Fin m)) (hσ : ∀ i, σ (e i) = e (π i))
    (k : Fin m) (hk : e k = 0) : pi2 e π hσ k = k := by sorry
