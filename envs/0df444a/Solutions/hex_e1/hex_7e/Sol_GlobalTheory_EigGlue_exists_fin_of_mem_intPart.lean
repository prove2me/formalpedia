-- Prove2me | solution 1 for GlobalTheory.EigGlue.exists_fin_of_mem_intPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:46:08.273203+00:00
-- url     : https://prove2.me/submissions/54ddc46c-5e7f-4bad-9562-b7ac353cf07d

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_27.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigGlue
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C]
  {E : Type} [Field E]
namespace GlobalTheory.EigGlue
theorem _root_.solution {z : C ⊗[ℤ] 𝓞 E} (hz : z ∈ intPart O C E) :
    ∃ (n : ℕ) (r : Fin n → O) (a : Fin n → 𝓞 E), z = ∑ k, algebraMap O C (r k) ⊗ₜ[ℤ] a k := by
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hz
  refine ⟨n, f, fun k => (g k).2.choose, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (g k).2.choose_spec, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
end GlobalTheory.EigGlue
