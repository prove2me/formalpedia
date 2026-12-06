-- Prove2me | solution 2 for GlobalTheory.LowIrr.lowShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:45:53.897793+00:00
-- url     : https://prove2.me/submissions/14b110c1-b98f-4dfb-a060-198d0fda4744

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Theorems.hex_92.hex_d5.Thm_GlobalTheory_LowIrr_degree_of_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5b.hex_09.Thm_GlobalTheory_KFixIrr_mem_lowOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr
namespace GlobalTheory.LowIrr
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k →
    x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k'),
    (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) ∧ f.IsHomogeneous (P * k + Q * k') := by
  intro P Q R S x k k' hx hx' f hf
  obtain ⟨hc, hdeg⟩ := (GlobalTheory.KFixIrr.mem_lowOne x _ f).1 hf
  have key : ∀ α ∈ f.support, ((∑ i : Fin P, ∑ d : Fin S, α (Sum.inl i, Sum.inr d)) = 0 ∧
      ∑ j : Fin Q, ∑ c : Fin R, α (Sum.inr j, Sum.inl c) = 0) ∧ α.degree = P * k + Q * k' := by
    intro α hα
    have h1 := degree_of_mem hx hx' hc hα
    have h2 : α.degree ≤ f.totalDegree := le_totalDegree hα
    omega
  refine ⟨fun l hl => ?_, fun d hd => ?_⟩
  · obtain ⟨α, hα, hl⟩ := mem_vars l |>.1 hl
    obtain ⟨⟨h1, h2⟩, -⟩ := key α hα
    rw [Finsupp.mem_support_iff] at hl
    rcases l with ⟨a | a, c | c⟩
    · rfl
    · exact absurd (Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h1 a (Finset.mem_univ _)) c
        (Finset.mem_univ _)) hl
    · exact absurd (Finset.sum_eq_zero_iff.1 (Finset.sum_eq_zero_iff.1 h2 a (Finset.mem_univ _)) c
        (Finset.mem_univ _)) hl
    · rfl
  · rw [← (key d (mem_support_iff.2 hd)).2, Finsupp.degree_eq_weight_one]
    rfl
end GlobalTheory.LowIrr
