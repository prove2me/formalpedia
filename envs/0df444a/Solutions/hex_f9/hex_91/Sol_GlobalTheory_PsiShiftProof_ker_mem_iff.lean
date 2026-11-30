-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.ker_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:25.581333+00:00
-- url     : https://prove2.me/submissions/3146f1f4-6334-44aa-9838-8b0331a8b110

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_61.hex_22.Thm_GlobalTheory_PsiShiftProof_iota_mem
import Theorems.hex_90.hex_03.Thm_GlobalTheory_PsiShiftProof_mem_of_iota_mem
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_PsiShiftProof_Dp_mono
import Theorems.hex_e6.hex_81.Thm_GlobalTheory_PsiShiftProof_mem_of_psi_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
  {R : RingPG k l} {ι : k⸨X⸩ →ₐ[k] k⸨X⸩} (hι : IsCyclotomic R ι)
include hι
variable {ψ : k⸨X⸩ →ₗ[k] k⸨X⸩} (hψ : ∀ x, ι (ψ x) = psiPi k l (ι x))
include hψ
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {a : ℤ} (h1 : 2 - (l : ℤ) ≤ a) (h2 : a ≤ 1) {x : k⸨X⸩} (hx : ψ x = 0) :
    x ∈ Dp k a ↔ ι x ∈ Dp k (l * a) := by
  refine ⟨fun h => ?_, fun h => mem_of_iota_mem hι (by linarith) h⟩
  rcases h2.eq_or_lt with rfl | h3
  · rw [mul_one]
    exact mem_of_psi_eq_zero k l (by simpa using iota_mem hι h) (by rw [← hψ, hx, map_zero])
  · exact Dp_mono (by linarith) (iota_mem hι h)
end GlobalTheory.PsiShiftProof
