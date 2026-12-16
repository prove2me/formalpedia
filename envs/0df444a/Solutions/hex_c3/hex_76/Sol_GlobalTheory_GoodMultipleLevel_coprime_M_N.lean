-- Prove2me | solution 1 for GlobalTheory.GoodMultipleLevel.coprime_M_N
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:19:35.652022+00:00
-- url     : https://prove2.me/submissions/8165e169-19fa-4236-8682-e044e1dc5ffc

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLevelMultipleSameAdelicPart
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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.GoodMultipleLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem _root_.solution {M d : ℕ} (hM : M ≠ 0) (hd : d.Prime) (hd2 : d ≠ 2) :
    Nat.Coprime M ((2 * (M / d ^ M.factorization d)) ^ 2 + d) := by
  have hdM : d ^ M.factorization d * (M / d ^ M.factorization d) = M := Nat.ordProj_mul_ordCompl_eq_self M d
  have hnd : ¬ d ∣ M / d ^ M.factorization d := Nat.not_dvd_ordCompl hd hM
  apply Nat.coprime_of_dvd
  intro p hp hpM hpN
  by_cases hpd : p = d
  · subst hpd
    have h1 : p ∣ (2 * (M / p ^ M.factorization p)) ^ 2 := (Nat.dvd_add_left dvd_rfl).1 hpN
    have h2 := hp.dvd_of_dvd_pow h1
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · have := Nat.le_of_dvd (by norm_num) h3
      have := hp.two_le
      omega
    · exact hnd h3
  · rw [← hdM] at hpM
    rcases (Nat.Prime.dvd_mul hp).1 hpM with h3 | h3
    · exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd).1 (hp.dvd_of_dvd_pow h3))
    · have h4 : p ∣ (2 * (M / d ^ M.factorization d)) ^ 2 :=
        Dvd.dvd.pow (Dvd.dvd.mul_left h3 2) (by norm_num)
      have h5 : p ∣ d := (Nat.dvd_add_right h4).1 hpN
      exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd).1 h5)
