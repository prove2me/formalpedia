-- Prove2me | solution 1 for GlobalTheory.ValCount.vord_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:42:13.988485+00:00
-- url     : https://prove2.me/submissions/a7dfe496-5448-49d1-ae2b-dc2af37fb0a0

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Theorems.hex_44.hex_98.Thm_GlobalTheory_ValCount_coe_vres
import Theorems.hex_b7.hex_d3.Thm_GlobalTheory_ValCount_vord_mul
import Theorems.hex_ae.hex_24.Thm_GlobalTheory_ValCount_vord_pow
import Theorems.hex_94.hex_26.Thm_GlobalTheory_ValCount_vord_of_isUnit
import Theorems.hex_60.hex_c7.Thm_GlobalTheory_ValCount_vord_irreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ValCount.coe_vres

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]
namespace GlobalTheory.ValCount
theorem _root_.solution (V : ValuationSubring L) [IsDiscreteValuationRing V] {a : V} (ha : a ≠ 0) :
    vord V (a : L) = (IsDiscreteValuationRing.addVal V a).toNat := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have h1 : ((u : V) : L) ≠ 0 := by simpa using u.ne_zero
  have h2 : (ϖ : L) ≠ 0 := by simpa using hϖ.ne_zero
  rw [IsDiscreteValuationRing.addVal_def' u hϖ k]
  push_cast
  rw [vord_mul V h1 (pow_ne_zero _ h2), vord_of_isUnit V u.isUnit, vord_pow, vord_irreducible V hϖ]
  simp
end GlobalTheory.ValCount
