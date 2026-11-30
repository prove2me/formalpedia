-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.assembleX_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:48.876164+00:00
-- url     : https://prove2.me/submissions/94de95e6-57f1-4576-a6a2-a133cd536d7e

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_06.hex_d6.Thm_GlobalTheory_PsiLemmaCompare_assembleX_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution : Function.Bijective (assembleX k l) := by
  have hpos : (0 : ℤ) < l := by exact_mod_cast hl.out.pos
  constructor
  · intro y z h
    funext j
    ext q
    rw [← assembleX_coeff, h, assembleX_coeff]
  · intro x
    have hb : ∀ j : Fin l, BddBelow (Function.support fun q : ℤ => x.coeff (l * q + (j : ℕ))) := by
      intro j
      refine ⟨-|x.order| - 1, fun q hq => ?_⟩
      have h1 : x.order ≤ l * q + (j : ℕ) := HahnSeries.order_le_of_coeff_ne_zero hq
      have h2 : ((j : ℕ) : ℤ) < l := by exact_mod_cast j.2
      by_contra hc
      push Not at hc
      have h3 := neg_abs_le x.order
      have h4 := abs_nonneg x.order
      nlinarith
    refine ⟨fun j => HahnSeries.ofSuppBddBelow _ (hb j), ?_⟩
    ext n
    have hn : n = l * (n / l) + ((⟨(n % l).toNat, by
        have := Int.emod_lt_of_pos n hpos; have := Int.emod_nonneg n hpos.ne'; omega⟩ : Fin l) : ℕ) := by
      have := Int.emod_nonneg n hpos.ne'
      simp only [Int.toNat_of_nonneg this]
      exact (Int.mul_ediv_add_emod n l).symm
    rw [hn, assembleX_coeff]
    simp
end GlobalTheory.PsiLemmaCompare
