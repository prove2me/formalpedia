-- Prove2me | solution 1 for GlobalTheory.MiTop.FirstVec.first_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T01:39:21.319731+00:00
-- url     : https://prove2.me/submissions/c30abc92-f681-4ea1-8545-1d62fc923977

import Mathlib
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_f9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecSingleAt
import Theorems.hex_2e.hex_45.Thm_GlobalTheory_MiTop_FirstVec_uniRow_all
import Theorems.hex_4c.hex_a6.Thm_GlobalTheory_MiTop_FirstVec_jX_eq
import Theorems.hex_80.hex_08.Thm_GlobalTheory_MiTop_FirstVec_last_row
import Theorems.hex_4c.hex_d9.Thm_GlobalTheory_MiTop_FirstVec_keeps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.FirstVec
variable {D : D7} {S S₀ S₁ : HSp D} {ρ : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
variable {d : HypDec S S₀ ρ} {d' : HypDec S S₁ ρ} {z : Fin S₀.rank → D.host.E} {z' : Fin S₁.rank → D.host.E}
namespace GlobalTheory.MiTop.FirstVec
theorem _root_.solution (hψ : ∃ s, psiE ψ s ≠ 1) (hz : z ≠ 0) (hz' : z' ≠ 0) (hZ : d.j0 *ᵥ ratV z = d'.j0 *ᵥ ratV z')
    (hN : flagN d = flagN d') (hc : ∀ n ∈ flagN d, psiBes ψ d 1 z n = psiBes ψ d' 1 z' n) (h0 : 0 < ρ) (r : Fin S.rank) :
    d.jX r ⟨0, h0⟩ = d'.jX r ⟨0, h0⟩ := by
  have hc' : ∀ n ∈ flagN d', psiBes ψ d' 1 z' n = psiBes ψ d 1 z n := fun n hn => (hc n (hN ▸ hn)).symm
  have hU := uniRow_all (keeps hψ hz' hZ hN hc) (keeps hψ hz hZ.symm hN.symm hc') (last_row hψ hz hz' hZ hN hc)
    (last_row hψ hz' hz hZ.symm hN.symm hc')
  rw [jX_eq hz hZ hN, Matrix.mul_apply, Finset.sum_eq_single ⟨0, h0⟩]
  · rw [hU _ _ le_rfl, if_pos rfl, mul_one]
  · intro p _ hp
    rw [hU p ⟨0, h0⟩ (Nat.zero_le _), if_neg hp.symm, mul_zero]
  · exact fun e => absurd (Finset.mem_univ _) e
end GlobalTheory.MiTop.FirstVec
