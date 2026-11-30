-- Prove2me | solution 1 for GlobalTheory.MomCrit.momInt_iff_norm_mahler_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:45:51.575782+00:00
-- url     : https://prove2.me/submissions/ce554297-9f4d-4755-b5d5-ccedce1bc671

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Theorems.hex_d8.hex_9c.Thm_GlobalTheory_MomCrit_evalFn_smul
import Theorems.hex_21.hex_11.Thm_GlobalTheory_MomCrit_evalFn_monomial
import Theorems.hex_28.hex_44.Thm_GlobalTheory_MomCrit_jetL_monomial
import Theorems.hex_91.hex_ce.Thm_GlobalTheory_MomCrit_mahler_eq_jetL
import Theorems.hex_b3.hex_a3.Thm_GlobalTheory_MomCrit_Bp_eq
import Theorems.hex_13.hex_e8.Thm_GlobalTheory_MomCrit_evalFn_Bm
import Theorems.hex_64.hex_f5.Thm_GlobalTheory_MomCrit_isMom_eval
import Theorems.hex_65.hex_7b.Thm_GlobalTheory_MomCrit_monomial_mem_span
import Theorems.hex_03.hex_38.Thm_GlobalTheory_MomCrit_eq_of_mem_span
import Theorems.hex_a1.hex_13.Thm_GlobalTheory_MomCrit_jet_eq_monoJet
import Theorems.hex_39.hex_71.Thm_GlobalTheory_MultiMahler_exists_measure_of_bounded_moments
import Theorems.hex_cc.hex_3b.Thm_GlobalTheory_MultiMahler_fwdDiff_binomC
import Theorems.hex_89.hex_05.Thm_GlobalTheory_MultiMahler_norm_binomC_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
namespace GlobalTheory.MomCrit
theorem _root_.solution : ∀ (q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℂ V] (κ : Type) [Fintype κ] (v : κ → V) (G : V → ℂ), ContDiff ℂ ⊤ G →
      (MomInt ι v G ↔ ∀ n, ‖ι (mahler v G n)‖ ≤ 1) := by
  intro q _ ι V _ _ κ _ v G hG
  classical
  constructor
  · rintro ⟨μ, hμ, h⟩ n
    rw [mahler_eq_jetL, isMom_eval ι h]
    refine (μ.le_opNorm _).trans (mul_le_one₀ hμ (norm_nonneg _) ?_)
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun a => ?_
    rw [evalFn_Bm, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => GlobalTheory.MultiMahler.norm_binomC_le _ _
  · intro h
    let e := Fintype.equivFin κ
    let c : (Fin (Fintype.card κ) → ℕ) → ℂ_[q] := fun n' => ι (mahler v G (n' ∘ e))
    obtain ⟨μ', hnorm, hsum⟩ :=
      GlobalTheory.MultiMahler.exists_measure_of_bounded_moments q (Fintype.card κ) c ⟨1, fun n' => h _⟩
    have hμ' : ‖μ'‖ ≤ 1 := (hnorm 1 zero_le_one).2 fun n' => h _
    let r : C(Fin (Fintype.card κ) → ℤ_[q], κ → ℤ_[q]) := ⟨fun a i => a (e i), by fun_prop⟩
    let T : C(κ → ℤ_[q], ℂ_[q]) →ₗ[ℂ_[q]] ℂ_[q] :=
      { toFun := fun F => μ' (F.comp r)
        map_add' := fun F F' => by rw [ContinuousMap.add_comp, map_add]
        map_smul' := fun s F => by rw [ContinuousMap.smul_comp, map_smul]; rfl }
    have hT : ∀ F, ‖T F‖ ≤ 1 * ‖F‖ := fun F => by
      refine (μ'.le_opNorm _).trans (mul_le_mul hμ' ?_ (norm_nonneg _) zero_le_one)
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun a => F.norm_coe_le_norm _
    refine ⟨T.mkContinuous 1 hT, LinearMap.mkContinuous_norm_le _ zero_le_one _, ?_⟩
    have hB : ∀ n, T.mkContinuous 1 hT (evalFn ι (Bm n)) = ι (mahler v G n) := by
      intro n
      change μ' ((evalFn ι (Bm n)).comp r) = _
      have hF : ∀ a, ((evalFn ι (Bm n)).comp r) a = ∏ i', GlobalTheory.MultiMahler.binomC (n (e.symm i')) (a i') := by
        intro a
        rw [ContinuousMap.comp_apply, evalFn_Bm, ← Equiv.prod_comp e.symm]
        simp [r]
      refine (hsum _ _ hF).unique ?_
      convert hasSum_single (f := fun m : Fin (Fintype.card κ) → ℕ =>
        c m * ∏ i, (fwdDiff (1 : ℤ_[q]))^[m i] (GlobalTheory.MultiMahler.binomC (q := q) (n (e.symm i))) 0) (n ∘ e.symm) ?_ using 1
      · simp [GlobalTheory.MultiMahler.fwdDiff_binomC, c, Function.comp_assoc]
      · intro m hm
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [GlobalTheory.MultiMahler.fwdDiff_binomC, if_neg (by simpa using hi)]), mul_zero]
    have hP := eq_of_mem_span ι (v := v) (G := G) (T.mkContinuous 1 hT) (fun n => by
      rw [Bp_eq, evalFn_smul, map_smul, hB, mahler_eq_jetL, map_smul, smul_eq_mul, smul_eq_mul, map_mul])
    intro k j f hf
    have hmm : Finsupp.toMultiset (Multiset.toFinsupp (↑(List.ofFn j) : Multiset κ)) = ↑(List.ofFn j) :=
      Multiset.toFinsupp_toMultiset _
    have hfe : f = evalFn ι (MvPolynomial.monomial (Multiset.toFinsupp (↑(List.ofFn j) : Multiset κ)) 1) :=
      ContinuousMap.ext fun a => by rw [hf, evalFn_monomial ι _ j hmm]
    rw [hfe, hP _ (monomial_mem_span _), jetL_monomial, jet_eq_monoJet hG j _ hmm]
end GlobalTheory.MomCrit
