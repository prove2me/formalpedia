-- Prove2me | solution 1 for GlobalTheory.RingFacts.ring_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:21:34.182127+00:00
-- url     : https://prove2.me/submissions/d92d93b3-5896-4dc8-8f34-2e6a4c6dc065

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_50.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootProdLinearFactorsStructure
import Theorems.hex_f6.hex_46.Thm_GlobalTheory_RingFacts_monic_Q
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_RingFacts_exists_lin_mul_of_ev_eq_zero
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_RingFacts_eq_algebraMap_add_lin_mul
import Theorems.hex_ab.hex_62.Thm_GlobalTheory_RingFacts_lin_mul_cofac
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_RingFacts_ev_cofac
import Theorems.hex_ad.hex_7f.Thm_GlobalTheory_RingFacts_eq_smul_cofac_of_lin_mul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
open GlobalTheory GlobalTheory.RingFacts
variable {O : Type} [CommRing O] {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.RingFacts
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] (S : Type) [Fintype S] [DecidableEq S]
    (a : S → O) (τ : S), Module.Free O (RS a) ∧ Module.Finite O (RS a) ∧
    lin a τ * cofac a τ = 0 ∧ ev a τ (cofac a τ) = ∏ s ∈ Finset.univ.erase τ, (a τ - a s) ∧
    (∀ r : RS a, ev a τ r = 0 → ∃ r', r = lin a τ * r') ∧
    (∃ g : RS a, cofac a τ = algebraMap O (RS a) (ev a τ (cofac a τ)) + lin a τ * g) ∧
    (∀ r : RS a, lin a τ * r = 0 → ∃ c : O, r = algebraMap O (RS a) c * cofac a τ) := by
  intro O _ _ S _ _ a τ
  let pb := AdjoinRoot.powerBasis' (monic_Q a)
  exact ⟨Module.Free.of_basis pb.basis, pb.finite, lin_mul_cofac a τ, ev_cofac a τ,
    exists_lin_mul_of_ev_eq_zero a τ, eq_algebraMap_add_lin_mul a τ (cofac a τ),
    eq_smul_cofac_of_lin_mul_eq_zero a τ⟩
end GlobalTheory.RingFacts
