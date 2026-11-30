-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_of_psi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:24.76642+00:00
-- url     : https://prove2.me/submissions/dc89284c-da71-4f1a-be2d-0ec26bb4980c

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_PsiShiftProof_mem_Dp_coeff
import Theorems.hex_f7.hex_09.Thm_GlobalTheory_PsiShiftProof_psi_coeff_zero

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
variable (k : Type) [Field k] (l : ℕ) [hl : Fact l.Prime]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {y : k⸨X⸩} (hy : y ∈ Dp k (l - 1)) (h : psiPi k l y = 0) : y ∈ Dp k l := by
  have h1 := psi_coeff_zero k l hy
  rw [h, HahnSeries.coeff_zero, eq_comm, zsmul_eq_mul, mul_eq_zero] at h1
  have h2 := h1.resolve_left (by simp)
  refine mem_Dp_coeff.2 fun m hm => ?_
  rcases eq_or_ne m (l - 1) with rfl | hne
  · exact h2
  · exact mem_Dp_coeff.1 hy m (by omega)
end GlobalTheory.PsiShiftProof
