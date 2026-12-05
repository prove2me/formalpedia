-- Prove2me | solution 1 for GlobalTheory.SteepMult.Filt.filt_basic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:13:00.08153+00:00
-- url     : https://prove2.me/submissions/552c992c-6bfb-4069-bdb9-bd94f61e9a00

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
import Theorems.hex_40.hex_90.Thm_GlobalTheory_SteepMult_Filt_kstable_range
import Theorems.hex_d3.hex_e5.Thm_GlobalTheory_SteepMult_phiN_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution : ∀ (R S : ℕ) (M : GKMod R S) (N : Submodule ℂ M.V), KStable M.act N → ∀ k : ℕ,
    KStable M.act (filt M.act N k) ∧
    filt M.act N (k + 1) = filt M.act N k ⊔ LinearMap.range (phiN M.act N (k + 1)) ∧ filt M.act N 0 ≤ N := by
  intro R S M N hN k
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ w hw
    refine Submodule.iSup_induction (fun j : Fin (k + 1) => LinearMap.range (phiN M.act N j))
      (motive := fun w => M.act Z w ∈ filt M.act N k) hw ?_ ?_ ?_
    · intro j w hw
      exact (le_iSup (fun j : Fin (k + 1) => LinearMap.range (phiN M.act N j)) j)
        (kstable_range M.lie N hN j Z hZ w hw)
    · simp
    · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · apply le_antisymm
    · refine iSup_le fun j => ?_
      refine Fin.lastCases ?_ (fun i => ?_) j
      · exact le_sup_right
      · exact le_sup_of_le_left (le_iSup (fun j : Fin (k + 1) => LinearMap.range (phiN M.act N j)) i)
    · refine sup_le (iSup_le fun i => ?_) ?_
      · exact le_iSup (fun j : Fin (k + 2) => LinearMap.range (phiN M.act N j)) i.castSucc
      · exact le_iSup (fun j : Fin (k + 2) => LinearMap.range (phiN M.act N j)) (Fin.last (k + 1))
  · refine iSup_le fun j => ?_
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rintro _ ⟨Ψ, rfl⟩
    rw [phiN_apply]
    refine Submodule.sum_mem _ fun g _ => ?_
    have : word M.act g = 1 := by simp [word]
    rw [this]; exact (Ψ g).2
