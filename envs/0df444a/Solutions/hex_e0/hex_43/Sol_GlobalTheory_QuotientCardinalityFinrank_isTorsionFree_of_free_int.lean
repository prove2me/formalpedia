-- Prove2me | solution 1 for GlobalTheory.QuotientCardinalityFinrank.isTorsionFree_of_free_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:34:30.281857+00:00
-- url     : https://prove2.me/submissions/a783f09a-9de1-45ea-908d-2fcca08b8d64

import Mathlib
import Definitions.hex_f2.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtLevOver
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTorsionBySetPowOfDivisibleNumberFieldStatement
import Definitions.hex_87.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfIsAlgClosedStatement
import Definitions.hex_4f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderTermSummable
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.EtLev
open scoped TensorProduct
open GlobalTheory GlobalTheory.QuotientCardinalityFinrank
namespace GlobalTheory.QuotientCardinalityFinrank
theorem _root_.solution (K : Type) [Field K] [NumberField K] (L : Type) [AddCommGroup L]
    [Module (𝓞 K) L] [Module.Free ℤ L] : Module.IsTorsionFree (𝓞 K) L := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun c y h => ?_
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  have hmem := Ideal.absNorm_mem (Ideal.span {c})
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp hmem
  have hne : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hc
  have : (Ideal.absNorm (Ideal.span {c})) • y = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (𝓞 K), ← hc', mul_smul, h, smul_zero]
  rw [← Nat.cast_smul_eq_nsmul ℤ] at this
  exact (smul_eq_zero.mp this).resolve_left (by exact_mod_cast hne)
end GlobalTheory.QuotientCardinalityFinrank
