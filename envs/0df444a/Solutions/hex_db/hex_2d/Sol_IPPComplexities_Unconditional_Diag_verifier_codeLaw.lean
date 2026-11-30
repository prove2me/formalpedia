-- Prove2me | solution 1 for IPPComplexities.Unconditional.Diag.verifier_codeLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:54:11.317134+00:00
-- url     : https://prove2.me/submissions/a6996b42-62b4-4705-8952-7c20d665038f

import Theorems.hex_70.hex_09.Thm_IPPComplexities_Unconditional_Diag_play_trunc
import Theorems.hex_e7.hex_35.Thm_IPPComplexities_Unconditional_Diag_pdepth_ptrunc
import Theorems.hex_b8.hex_f1.Thm_IPPComplexities_Unconditional_Diag_accProb_pure_emb
import Theorems.hex_75.hex_de.Thm_IPPComplexities_Unconditional_Diag_kuhn
namespace IPPComplexities.Unconditional.Diag
namespace Law
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]
variable {n : ℕ}
noncomputable def nu (W : Verifier n) : PMF (Plan n) := W.law.map (fun s => ptrunc (dep n) s.1)
theorem nu_support (W : Verifier n) : ∀ s ∈ (nu W).support, pdepth s ≤ dep n := by
  intro s hs
  rw [nu, PMF.mem_support_map_iff] at hs
  obtain ⟨a, _, rfl⟩ := hs
  exact pdepth_ptrunc _ _
theorem exec_verdict_eq (W : Verifier n) (q c : ℕ) (hB : Bounded W q c) (hd : q + c ≤ dep n)
    (y : Input n) (Pb : Prover) :
    ((execution W y Pb).map Outcome.verdict) true =
      ∑' s, nu W s * ((play y Pb s []).map Outcome.verdict) true := by
  unfold execution
  rw [PMF.map_bind]
  have hc : (W.law.bind fun s => (play y Pb s.1 []).map Outcome.verdict) =
      W.law.bind fun s => (play y Pb (ptrunc (dep n) s.1) []).map Outcome.verdict := by
    apply bind_congr_supp
    intro s hs
    rw [play_trunc y Pb s.1 [] (dep n)]
    intro o ho
    have := hB y Pb o (by unfold execution; rw [PMF.mem_support_bind_iff]; exact ⟨s, hs, ho⟩)
    omega
  rw [hc]
  calc _ = ((nu W).bind (fun s => (play y Pb s []).map Outcome.verdict)) true := by
        rw [nu, PMF.bind_map]; rfl
    _ = _ := PMF.bind_apply _ _ _
theorem le_one_ne_top {α : Type} (p : PMF α) (a : α) : p a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one p a)
theorem vp_eq (W : Verifier n) (q c : ℕ) (hB : Bounded W q c) (hd : q + c ≤ dep n)
    (y : Input n) (Pb : Prover) :
    verdictProbability W y Pb true = ∑' s, (nu W s).toReal * accProb (play y Pb s []) := by
  unfold verdictProbability
  rw [exec_verdict_eq W q c hB hd y Pb, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun s => ?_
    rw [ENNReal.toReal_mul]; rfl
  · intro s
    exact ENNReal.mul_ne_top (le_one_ne_top _ _) (le_one_ne_top _ _)
theorem pure_verdict (y : Input n) (P : ℕ) (s : Plan n) (hs : pdepth s ≤ dep n) :
    ((play y (pureProver P) s []).map Outcome.verdict) true =
      if runCT n (emb s) (idx (inputList y)) P then 1 else 0 := by
  have h := accProb_pure_emb y P s hs
  unfold accProb at h
  have hne := le_one_ne_top ((play y (pureProver P) s []).map Outcome.verdict) true
  split_ifs at h ⊢
  · exact (ENNReal.toReal_eq_one_iff _).1 h
  · rcases (ENNReal.toReal_eq_zero_iff _).1 h with h0 | h0
    · exact h0
    · exact absurd h0 hne
theorem pure_sum (W : Verifier n) (q c : ℕ) (hB : Bounded W q c) (hd : q + c ≤ dep n)
    (y : Input n) (P : ℕ) :
    verdictProbability W y (pureProver P) true =
      ∑ T, ((nu W).map emb T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0) := by
  unfold verdictProbability
  rw [exec_verdict_eq W q c hB hd y (pureProver P)]
  have h1 : (∑' s, nu W s * ((play y (pureProver P) s []).map Outcome.verdict) true) =
      ∑' s, nu W s * (if runCT n (emb s) (idx (inputList y)) P then 1 else 0) := by
    refine tsum_congr fun s => ?_
    by_cases hs : s ∈ (nu W).support
    · rw [pure_verdict y P s (nu_support W s hs)]
    · rw [PMF.mem_support_iff, not_not] at hs
      simp [hs]
  have h2 : (∑' s, nu W s * (if runCT n (emb s) (idx (inputList y)) P then 1 else 0)) =
      ∑ T, (nu W).map emb T * (if runCT n T (idx (inputList y)) P then 1 else 0) := by
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun s => ?_
    rw [Finset.sum_eq_single (emb s)]
    · simp
    · intro T _ hT; simp [hT]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [ENNReal.toReal_mul]
    split_ifs <;> simp
  · intro T _
    exact ENNReal.mul_ne_top (le_one_ne_top _ _) (by split_ifs <;> simp)
end Law
open Law in
theorem _root_.solution (n : ℕ) (W : Verifier n) (q c : ℕ) (hB : Bounded W q c)
    (hd : q + c ≤ dep n) : ∃ μ : PMF (CT n),
      (∀ (y : Input n) (P : ℕ), verdictProbability W y (pureProver P) true =
          ∑ T, (μ T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0)) ∧
      (∀ (y : Input n) (Pb : Prover), ∃ P < 2 ^ slots n, verdictProbability W y Pb true ≤
          ∑ T, (μ T).toReal * (if runCT n T (idx (inputList y)) P then 1 else 0)) := by
  refine ⟨(nu W).map emb, fun y P => pure_sum W q c hB hd y P, fun y Pb => ?_⟩
  obtain ⟨P, hP, hle⟩ := kuhn (nu W) (nu_support W) y Pb
  refine ⟨P, hP, ?_⟩
  rw [vp_eq W q c hB hd y Pb, ← pure_sum W q c hB hd y P, vp_eq W q c hB hd y (pureProver P)]
  exact hle
end IPPComplexities.Unconditional.Diag
