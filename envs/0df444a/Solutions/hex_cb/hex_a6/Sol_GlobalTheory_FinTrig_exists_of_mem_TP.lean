-- Prove2me | solution 1 for GlobalTheory.FinTrig.exists_of_mem_TP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:56:09.352163+00:00
-- url     : https://prove2.me/submissions/cc83d136-1382-41fb-9a39-7a955e1a4c7c

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_93.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntLevelSchwartzBruhatFiniteAdelicStatement
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharSeparatesIntegralFiniteAdelesStatement
import Definitions.hex_d3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTrigPolynomialAnnihilatingAdelicSchwartz
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FinTrig
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
local notation "Ô" => GroundTheory.Global.integralFiniteAdeles (𝓞 F) F
namespace GlobalTheory.FinTrig
theorem _root_.solution (ψ : AddChar (AF F) ℂ) {P : (κ → AF F) → ℂ} (h : P ∈ TP ψ) :
    ∃ (s : Finset (κ → AF F)) (c : (κ → AF F) → ℂ), (∀ q ∈ s, ∀ i, evI F (q i) = 0) ∧
      ∀ x, P x = ∑ q ∈ s, c q * ψ (x ⬝ᵥ q) := by
  rw [TP, Finsupp.mem_span_image_iff_linearCombination] at h
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.support, l, fun q hq => (Finsupp.mem_supported ℂ l).1 hl hq, fun x => ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  rfl
end GlobalTheory.FinTrig
