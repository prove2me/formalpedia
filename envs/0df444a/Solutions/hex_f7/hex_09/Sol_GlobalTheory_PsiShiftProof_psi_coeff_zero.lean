-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psi_coeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:03:10.883853+00:00
-- url     : https://prove2.me/submissions/aeae1ab8-21db-4236-b7d4-c48d83130877

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_PsiShiftProof_mem_Dp_coeff
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_PsiShiftProof_psi_coeff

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
theorem _root_.solution {y : k⸨X⸩} (hy : y ∈ Dp k (l - 1)) :
    (psiPi k l y).coeff 0 = ((-1 : ℤ) ^ (l - 1)) • y.coeff (l - 1) := by
  have h1 := hl.out.pos
  rw [psi_coeff, Finset.sum_eq_single (l - 1)]
  · congr 2; omega
  · intro i hi hne
    have := Finset.mem_range.1 hi
    rw [mem_Dp_coeff.1 hy, smul_zero]
    omega
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
end GlobalTheory.PsiShiftProof
