-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.StepIdx.phi_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:56:54.256936+00:00
-- url     : https://prove2.me/submissions/f7f4433b-e5a2-4114-a6fb-f6895fef0095

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_f6.hex_fd.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_phi_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.StepIdx
theorem _root_.solution {ϖ : kˣ} (h : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) (d : ℕ) (g : filt ϖ x d) :
    phi h hx d g = 1 ↔ ∀ p : diagPairs n d, valuation k ((g.1 : Matrix (Fin n) (Fin n) k) p.1.1 p.1.2) ≤
      valuation k (((ϖ ^ (x p.1.1 - x p.1.2) : kˣ)) : k) := by
  rw [phi_apply, ← ofAdd_zero, Multiplicative.ofAdd.apply_eq_iff_eq, funext_iff]
  refine forall_congr' fun p => ?_
  rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_span_iff h _ (pair_nonneg hx p), ent_coe g.2.1]
end GlobalTheory.CompanionTheory.IwJac.StepIdx
