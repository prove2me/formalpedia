-- Prove2me | solution 1 for GlobalTheory.EmbChart.isIdemAt_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:20:11.710184+00:00
-- url     : https://prove2.me/submissions/c451ad04-7cc0-44b6-82d9-e11386600650

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Theorems.hex_94.hex_1d.Thm_GlobalTheory_EmbChart_isSplitIdem_idem
import Theorems.hex_04.hex_e7.Thm_GlobalTheory_EmbChart_finPart_idem_mul_mem_iff
import Theorems.hex_ef.hex_7f.Thm_GlobalTheory_AdelicU_mem_splitPrime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EmbChart
open GlobalTheory.AdelicU
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.EmbChart
theorem _root_.solution (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) : IsIdemAt (idem τ) (splitPrime τ) := by
  refine ⟨isSplitIdem_idem τ, fun x hx => ?_⟩
  have h0 : Valued.v (τ x) ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero τ).2 (RingOfIntegers.coe_ne_zero_iff.2 hx))
  have h1 : splitProj τ (compFin D.host.F D.host.E v (incA D (x : D.host.E)⁻¹)) = τ (x : D.host.E)⁻¹ := by
    change splitProj τ (evFin D.host.F v 1 ⊗ₜ _) = _
    rw [splitProj_tmul, map_one, one_mul]; rfl
  rw [finPart_idem_mul_mem_iff, h1, mem_splitPrime, HeightOneSpectrum.mem_adicCompletionIntegers,
    map_inv₀, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 h0)]
end GlobalTheory.EmbChart
