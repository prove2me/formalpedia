-- Prove2me | solution 1 for LateralTheory.Q.SFewOfCut.not_dvd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:56.27016+00:00
-- url     : https://prove2.me/submissions/e0bdc92e-e8bb-46c5-ab52-801e360cf971

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut
import Theorems.hex_0f.hex_b0.Thm_LateralTheory_Q_SFewOfCut_not_dvd_pow_sub_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut
namespace LateralTheory.Q.SFewOfCut
theorem _root_.solution (l c M i j : ℕ) (hl : l.Prime) (hc : 1 ≤ c) (hM : M < l ^ c) (hij : j < i) (hi : i < M) :
    ¬ (l : ℤ) ^ (c + M) ∣ (1 + (l : ℤ) ^ c) ^ i - (1 + (l : ℤ) ^ c) ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  intro h
  have h1 : (1 + (l : ℤ) ^ c) ^ (j + d) - (1 + (l : ℤ) ^ c) ^ j =
      (1 + (l : ℤ) ^ c) ^ j * ((1 + (l : ℤ) ^ c) ^ d - 1) := by ring
  rw [h1] at h
  have hco : IsCoprime (l : ℤ) (1 + (l : ℤ) ^ c) := by
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le hc
    exact ⟨-(l : ℤ) ^ c', 1, by ring⟩
  exact not_dvd_pow_sub_one l c M d hl hM (by omega) (by omega) (hco.pow.dvd_of_dvd_mul_left h)
end LateralTheory.Q.SFewOfCut
