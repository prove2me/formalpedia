-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.psi_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:08:00.473264+00:00
-- url     : https://prove2.me/submissions/455e411c-f939-45ad-a521-9c4d0f740567

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_58.hex_de.Thm_GlobalTheory_PsiShiftProof_psi_pow_mul
import Theorems.hex_69.hex_b2.Thm_GlobalTheory_PsiShiftProof_psi_assemble
import Theorems.hex_00.hex_ce.Thm_GlobalTheory_PsiLemmaCompare_assemble_bijective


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
theorem _root_.solution (σ : k⸨X⸩ →+* k⸨X⸩) (hφ : ∀ x, σ (phiPi k l x) = phiPi k l (σ x))
    (hj : ∀ j : ℕ, 0 < j → j < l → ∃ (i : ℕ) (w : k⸨X⸩), 0 < i ∧ i < l ∧
      σ ((1 + vv k) ^ j) = (1 + vv k) ^ i * phiPi k l w) (x : k⸨X⸩) :
    psiPi k l (σ x) = σ (psiPi k l x) := by
  obtain ⟨y, rfl⟩ := (assemble_bijective k l).2 x
  rw [psi_assemble, assemble, map_sum, map_sum, Finset.sum_eq_single 0]
  · have := psi_pow_mul k l hl.out.pos (σ (y 0))
    simpa [hφ] using this
  · intro j _ hj0
    obtain ⟨i, w, h0, h1, h2⟩ := hj j (Nat.pos_of_ne_zero (by simpa using hj0)) j.2
    rw [map_mul, h2, hφ, mul_assoc, ← map_mul, psi_pow_mul k l h1, if_neg h0.ne']
  · simp
end GlobalTheory.PsiShiftProof
