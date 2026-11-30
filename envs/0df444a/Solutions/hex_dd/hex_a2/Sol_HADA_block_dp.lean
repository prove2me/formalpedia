-- Prove2me | solution 1 for HADA.block_dp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:26:49.37613+00:00
-- url     : https://prove2.me/submissions/aed4a668-129f-4eeb-b877-15f7b28f4f78

import Definitions.hex_bd.hex_8a.Def_HADA_Defs
import Theorems.hex_58.hex_e2.Thm_HADA_vecMeas_isProb
import Theorems.hex_8e.hex_55.Thm_HADA_noiseMeas_isProb
import Theorems.hex_3d.hex_2c.Thm_HADA_seed_measurableSet
import Theorems.hex_06.hex_9f.Thm_HADA_seed_measurable
import Theorems.hex_50.hex_a3.Thm_HADA_dlap_shift
import Theorems.hex_46.hex_dd.Thm_HADA_vecMeas_singleton
import Theorems.hex_aa.hex_d4.Thm_HADA_aboveThreshold_ratio
import Theorems.hex_91.hex_05.Thm_HADA_answer_ratio
import Theorems.hex_d7.hex_07.Thm_HADA_noise_tail
import Theorems.hex_6f.hex_97.Thm_HierADA_lemma_3_6
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Theorems.hex_e8.hex_a4.Thm_HADA_Proc_run_valid
import Theorems.hex_4f.hex_71.Thm_HADA_Proc_run_resp
import Theorems.hex_7c.hex_3a.Thm_HADA_Proc_run_law
import Theorems.hex_fd.hex_31.Thm_HADA_compose
import Definitions.hex_8b.hex_ca.Def_ContinualCounting_IsApproxDP
set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
section PrivStruct
variable {prm : Prm}
lemma priv_take_succ (T : Hist (Comp prm)) (i : ℕ) (hi : i < T.length) :
    fold (T.take (i + 1)) = St.step (fold (T.take i)) (T[i]'hi) := by
  unfold fold
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.foldl_append]
  rfl
lemma priv_upd_le (f : ℕ → ℕ) (a e : ℕ) : f e ≤ Function.update f a (f a + 1) e := by
  rw [Function.update_apply]
  split_ifs with he
  · subst he; omega
  · exact le_rfl
lemma priv_step_mono (st : St) (x : Comp prm × ℤ) :
    st.ans.length ≤ (St.step st x).ans.length ∧ ∀ e, st.T e ≤ (St.step st x).T e := by
  rcases x with ⟨c | c, r⟩
  · simp [St.step]
  · simp only [St.step]
    split_ifs <;> refine ⟨le_rfl, fun e => ?_⟩ <;> dsimp only <;>
      first | exact le_rfl | exact priv_upd_le _ _ _
lemma priv_fold_mono (T : Hist (Comp prm)) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ T.length) :
    (fold (T.take i)).ans.length ≤ (fold (T.take i')).ans.length ∧
      ∀ e, (fold (T.take i)).T e ≤ (fold (T.take i')).T e := by
  induction i', hii using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ => le_rfl⟩
  | succ m hm ih =>
    have hm' : m < T.length := by omega
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [priv_take_succ T m hm']
    obtain ⟨h3, h4⟩ := priv_step_mono (fold (T.take m)) (T[m])
    exact ⟨h1.trans h3, fun e => (h2 e).trans (h4 e)⟩
lemma priv_next_inl (h : Hist (Comp prm)) (t : Fin prm.k)
    (hn : next prm h = some (Sum.inl t)) : t.val = (fold h).ans.length := by
  unfold next at hn
  dsimp only at hn
  split_ifs at hn with h1 h2 h3 <;>
    first | (simp at hn; done) | (simp only [Option.some.injEq, Sum.inl.injEq] at hn; rw [← hn])
lemma priv_next_inr (h : Hist (Comp prm)) (e : Fin prm.p) (φ : Fin prm.Bmax)
    (hn : next prm h = some (Sum.inr (e, φ))) :
    e.val = (fold h).e ∧ φ.val = (fold h).T (fold h).e ∧ φ.val < prm.B e.val ∧
      e.val + 1 < prm.p := by
  unfold next at hn
  dsimp only at hn
  split_ifs at hn with h1 h2 h3 <;> try (simp at hn; done)
  simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at hn
  obtain ⟨he, hφ⟩ := hn
  subst he; subst hφ
  exact ⟨rfl, rfl, h3.1, h2⟩
lemma priv_ans_once (T : Hist (Comp prm))
    (hnext : ∀ i (hi : i < T.length), next prm (T.take i) = some (T[i]'hi).1)
    (t : Fin prm.k) (i i' : ℕ) (hi : i < T.length) (hi' : i' < T.length)
    (h1 : (T[i]'hi).1 = Sum.inl t) (h2 : (T[i']'hi').1 = Sum.inl t) : i = i' := by
  by_contra hne
  wlog hlt : i < i' generalizing i i'
  · exact this i' i hi' hi h2 h1 (Ne.symm hne) (by omega)
  have a1 := priv_next_inl _ t (h1 ▸ hnext i hi)
  have a2 := priv_next_inl _ t (h2 ▸ hnext i' hi')
  have hs := priv_take_succ T i hi
  have hst : (fold (T.take (i + 1))).ans.length = (fold (T.take i)).ans.length + 1 := by
    rw [hs]
    rcases hx : T[i] with ⟨c, r⟩
    rw [hx] at h1
    simp only at h1
    subst h1
    simp [St.step]
  have hm := (priv_fold_mono T (i + 1) i' (by omega) hi'.le).1
  omega
lemma priv_trig_last (T : Hist (Comp prm))
    (hnext : ∀ i (hi : i < T.length), next prm (T.take i) = some (T[i]'hi).1)
    (c : Fin prm.p × Fin prm.Bmax) (i i' : ℕ) (hi : i < T.length) (hi' : i' < T.length)
    (hii : i < i') (h1 : (T[i]'hi).1 = Sum.inr c) (h2 : (T[i']'hi').1 = Sum.inr c) :
    (T[i]'hi).2 ≠ 1 := by
  intro hr
  obtain ⟨e, φ⟩ := c
  obtain ⟨a1, b1, -, -⟩ := priv_next_inr _ e φ (h1 ▸ hnext i hi)
  obtain ⟨a2, b2, -, -⟩ := priv_next_inr _ e φ (h2 ▸ hnext i' hi')
  have hs := priv_take_succ T i hi
  have hst : (fold (T.take (i + 1))).T e.val = (fold (T.take i)).T e.val + 1 := by
    rw [hs]
    rcases hx : T[i] with ⟨c, r⟩
    rw [hx] at h1 hr
    simp only at h1 hr
    subst h1; subst hr
    simp [St.step, ← a1]
  have hm := (priv_fold_mono T (i + 1) i' (by omega) hi'.le).2 e.val
  rw [← a1] at b1
  rw [← a2] at b2
  omega
end PrivStruct
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
section PrivComp
variable {X : Type} {prm : Prm}
lemma priv_regWeights_scale (τ : ℝ) (r : ℕ) (G : Fin r → ℝ) :
    HierADA.regWeights τ r G = HierADA.regWeights 1 r (fun i => τ * G i) := by
  have h : ∀ v, HierADA.objective τ r G v = HierADA.objective 1 r (fun i => τ * G i) v := by
    intro v; unfold HierADA.objective
    rw [Finset.mul_sum, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  unfold HierADA.regWeights; simp only [h]
lemma priv_nb_symm {D : Type} {n : ℕ} {s s' : Fin n → D}
    (h : PrivLearn.Generic.Neighbors s s') : PrivLearn.Generic.Neighbors s' s := by
  obtain ⟨i, hi, hj⟩ := h
  exact ⟨i, fun h => hi h.symm, fun j hj' => (hj j hj').symm⟩
lemma priv_mu_congr (D1 D2 : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (st : St) (b : Fin prm.p) (f : StatisticalQuery X)
    (h : D1 b = D2 b) : mu prm D1 Q st b f = mu prm D2 Q st b f := by
  simp only [mu, wts, h]
lemma priv_mu_sens (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X)
    (st : St) (j : Fin prm.p) (s s' : Fin (prm.n j) → X) (hn : 1 ≤ prm.n j)
    (hnb : PrivLearn.Generic.Neighbors s s') (b : Fin prm.p) (f : StatisticalQuery X) :
    |mu prm (Function.update S j s) Q st b f - mu prm (Function.update S j s') Q st b f| ≤
      16 / prm.n j := by
  have hn' : (0 : ℝ) < prm.n j := by exact_mod_cast hn
  by_cases hb : b = j
  · subst hb
    simp only [mu, wts, Function.update_self]
    split_ifs with ha
    · obtain ⟨i0, -, hrest⟩ := hnb
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i0
        (fun i _ hi => by rw [hrest i hi]; ring) (by simp)]
      have h1 := (f (s i0)).2
      have h2 := (f (s' i0)).2
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / prm.n b)]
      have habs : |(f (s i0) : ℝ) - (f (s' i0) : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      calc 1 / (prm.n b : ℝ) * |(f (s i0) : ℝ) - (f (s' i0) : ℝ)| ≤ 1 / prm.n b * 1 :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ ≤ 16 / prm.n b := by
            rw [mul_one]; exact div_le_div_of_nonneg_right (by norm_num) hn'.le
    · rw [priv_regWeights_scale prm.τ (prm.n b) (fun i => score Q st b.val (s i)),
        priv_regWeights_scale prm.τ (prm.n b) (fun i => score Q st b.val (s' i))]
      exact (HierADA.lemma_3_6 1 one_pos (prm.n b) hn).2
        (fun x => prm.τ * score Q st b.val x) f s s' hnb
  · rw [priv_mu_congr (Function.update S j s) (Function.update S j s') Q st b f
      (by rw [Function.update_of_ne hb, Function.update_of_ne hb])]
    simp only [sub_self, abs_zero]; positivity
lemma priv_floor_sub (x y : ℝ) : |⌊x⌋ - ⌊y⌋| ≤ (⌈|x - y|⌉₊ : ℤ) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  have h5 := Nat.le_ceil |x - y|
  have h6 := le_abs_self (x - y)
  have h7 := neg_abs_le (x - y)
  have a : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < (⌈|x - y|⌉₊ : ℝ) + 1 := by push_cast; linarith
  have b : -((⌈|x - y|⌉₊ : ℝ) + 1) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
  have a' : (⌊x⌋ - ⌊y⌋ : ℤ) < (⌈|x - y|⌉₊ : ℤ) + 1 := by exact_mod_cast a
  have b' : -((⌈|x - y|⌉₊ : ℤ) + 1) < (⌊x⌋ - ⌊y⌋ : ℤ) := by exact_mod_cast b
  rw [abs_le]; constructor <;> omega
noncomputable def priv_xv (prm : Prm) (D : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (T : Hist (Comp prm)) (e : Fin prm.p)
    (he : e.val + 1 < prm.p) (m : ℕ) : ℝ :=
  (if (fold (T.take (m - 1))).sg then -1 else 1) *
    (mu prm D Q (fold (T.take (m - 1))) ⟨e.val + 1, he⟩ (Q (fold (T.take (m - 1))).ans) -
      mu prm D Q (fold (T.take (m - 1))) e (Q (fold (T.take (m - 1))).ans)) - prm.τ
lemma priv_resp_phase (D : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (T : Hist (Comp prm)) (e : Fin prm.p) (φ : Fin prm.Bmax)
    (he : e.val + 1 < prm.p) (i : ℕ) (hiT : i ≤ T.length) (hi : i + 1 < prm.F + 1)
    (η : Fin (prm.F + 1) → ℤ) :
    resp prm D Q (Sum.inr (e, φ)) (T.take i) η =
      if prm.γ * (η 0 : ℝ) ≤ priv_xv prm D Q T e he (i + 1) + prm.γ * (η ⟨i + 1, hi⟩ : ℝ)
      then 1 else 0 := by
  have hl : (T.take i).length = i := by simp [hiT]
  unfold resp priv_xv
  simp only [dif_pos he, Nat.add_sub_cancel]
  have hv : (if hv : (T.take i).length + 1 < prm.F + 1 then η ⟨(T.take i).length + 1, hv⟩ else 0)
      = η ⟨i + 1, hi⟩ := by
    rw [dif_pos (by omega)]; congr 2; omega
  rw [hv]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
lemma priv_resp_ans (D : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (t : Fin prm.k) (h : Hist (Comp prm))
    (η : Fin (prm.F + 1) → ℤ) :
    resp prm D Q (Sum.inl t) h η =
      (if hp : 0 < prm.p then ⌊mu prm D Q (fold h) ⟨0, hp⟩ (Q (fold h).ans) / prm.γ⌋ else 0)
        + η 0 := rfl
end PrivComp
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
section PrivRatio
variable {X : Type} {prm : Prm}
lemma priv_proc_resp (D : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X) :
    (proc prm D Q).resp = resp prm D Q := rfl
lemma priv_le_exp_mul (e : ℝ) (he : 0 ≤ e) (a : ENNReal) :
    a ≤ ENNReal.ofReal (Real.exp e) * a := by
  calc a = 1 * a := (one_mul a).symm
    _ ≤ ENNReal.ofReal (Real.exp e) * a := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp he)
lemma priv_cons_congr (D1 D2 : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X) (c : Comp prm) (T : Hist (Comp prm))
    (h : ∀ i (hi : i < T.length), (T[i]'hi).1 = c →
      ∀ η, resp prm D1 Q c (T.take i) η = resp prm D2 Q c (T.take i) η) :
    (proc prm D1 Q).cons c T = (proc prm D2 Q).cons c T := by
  ext η
  simp only [Proc.cons, priv_proc_resp, Set.mem_ofPred_eq]
  constructor
  · intro H i hi hc; rw [← h i hi hc η]; exact H i hi hc
  · intro H i hi hc; rw [h i hi hc η]; exact H i hi hc
lemma priv_ans_ratio (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X)
    (j : Fin prm.p) (s1 s2 : Fin (prm.n j) → X) (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ)
    (hn : 1 ≤ prm.n j) (hnb : PrivLearn.Generic.Neighbors s1 s2) (T : Hist (Comp prm))
    (hnext : ∀ i (hi : i < T.length), next prm (T.take i) = some (T[i]'hi).1) (t : Fin prm.k) :
    vecMeas (prm.F + 1) prm.σ ((proc prm (Function.update S j s1) Q).cons (Sum.inl t) T) ≤
      ENNReal.ofReal (Real.exp (3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ)) *
        vecMeas (prm.F + 1) prm.σ ((proc prm (Function.update S j s2) Q).cons (Sum.inl t) T) := by
  have hσ0 : (0 : ℝ) < prm.σ := by linarith
  have hε : 0 ≤ 3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ := by positivity
  by_cases hex : ∃ i, ∃ hi : i < T.length, (T[i]'hi).1 = Sum.inl t
  · obtain ⟨i0, hi0, hc0⟩ := hex
    have key : ∀ D : (j : Fin prm.p) → Fin (prm.n j) → X, (proc prm D Q).cons (Sum.inl t) T =
        {η | (if hp : 0 < prm.p then
          ⌊mu prm D Q (fold (T.take i0)) ⟨0, hp⟩ (Q (fold (T.take i0)).ans) / prm.γ⌋ else 0)
            + η 0 = (T[i0]'hi0).2} := by
      intro D; ext η
      simp only [Proc.cons, priv_proc_resp, Set.mem_ofPred_eq]
      constructor
      · intro H; have h1 := H i0 hi0 hc0; rw [priv_resp_ans] at h1; exact h1
      · intro H i hi hc
        have := priv_ans_once T hnext t i i0 hi hi0 hc hc0
        subst this
        rw [priv_resp_ans]; exact H
    rw [key, key]
    refine le_trans (answer_ratio (prm.F + 1) prm.σ hσ 0 _
      (if hp : 0 < prm.p then ⌊mu prm (Function.update S j s2) Q (fold (T.take i0)) ⟨0, hp⟩
        (Q (fold (T.take i0)).ans) / prm.γ⌋ else 0) _
      ⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ ?_) ?_
    · split_ifs with hp
      · refine le_trans (priv_floor_sub _ _) ?_
        have hm := priv_mu_sens S Q (fold (T.take i0)) j s1 s2 hn hnb ⟨0, hp⟩
          (Q (fold (T.take i0)).ans)
        have : |mu prm (Function.update S j s1) Q (fold (T.take i0)) ⟨0, hp⟩
              (Q (fold (T.take i0)).ans) / prm.γ -
            mu prm (Function.update S j s2) Q (fold (T.take i0)) ⟨0, hp⟩
              (Q (fold (T.take i0)).ans) / prm.γ| ≤ (16 / (prm.n j : ℝ)) / prm.γ := by
          rw [← sub_div, abs_div, abs_of_pos hγ]
          exact div_le_div_of_nonneg_right hm hγ.le
        exact_mod_cast Nat.ceil_mono this
      · simp
    · have h3 : (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ ≤
          3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ := by
        apply div_le_div_of_nonneg_right _ hσ0.le
        have := Nat.cast_nonneg (α := ℝ) ⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊
        linarith
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h3)) le_rfl
  · have e1 : ∀ D : (j : Fin prm.p) → Fin (prm.n j) → X,
        (proc prm D Q).cons (Sum.inl t) T = Set.univ := by
      intro D; ext η
      simp only [Proc.cons, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i hi hc; exact absurd ⟨i, hi, hc⟩ hex
    rw [e1, e1]; exact priv_le_exp_mul _ hε _
open Classical in
noncomputable def priv_P (T : Hist (Comp prm)) (c : Comp prm) : Finset (Fin (prm.F + 1)) :=
  Finset.univ.filter (fun m => ∃ i, ∃ hi : i < T.length, m.val = i + 1 ∧ (T[i]'hi).1 = c)
open Classical in
noncomputable def priv_o (T : Hist (Comp prm)) (m : Fin (prm.F + 1)) : Bool :=
  decide (∃ i, ∃ hi : i < T.length, m.val = i + 1 ∧ (T[i]'hi).2 = 1)
lemma priv_o_iff (T : Hist (Comp prm)) (i : ℕ) (hi : i < T.length) (hm : i + 1 < prm.F + 1) :
    priv_o T ⟨i + 1, hm⟩ = true ↔ (T[i]'hi).2 = 1 := by
  unfold priv_o; rw [decide_eq_true_iff]
  constructor
  · rintro ⟨i', hi', hii', h'⟩
    have : i' = i := by simp only at hii'; omega
    subst this; exact h'
  · intro h; exact ⟨i, hi, rfl, h⟩
lemma priv_mem_P (T : Hist (Comp prm)) (c : Comp prm) (m : Fin (prm.F + 1)) :
    m ∈ priv_P T c ↔ ∃ i, ∃ hi : i < T.length, m.val = i + 1 ∧ (T[i]'hi).1 = c := by
  unfold priv_P; simp
lemma priv_xv_sens (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X)
    (j : Fin prm.p) (s1 s2 : Fin (prm.n j) → X) (hγ : 0 < prm.γ) (hn : 1 ≤ prm.n j)
    (hnb : PrivLearn.Generic.Neighbors s1 s2) (T : Hist (Comp prm)) (e : Fin prm.p)
    (he : e.val + 1 < prm.p) (m : ℕ) :
    |priv_xv prm (Function.update S j s1) Q T e he m -
        priv_xv prm (Function.update S j s2) Q T e he m| ≤
      (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) * prm.γ := by
  have hb : 16 / (prm.n j : ℝ) ≤ (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) * prm.γ := by
    have := Nat.le_ceil ((16 / (prm.n j : ℝ)) / prm.γ)
    rw [div_le_iff₀ hγ] at this; exact this
  unfold priv_xv
  have key : ∀ (q a1 b1 a2 b2 τ : ℝ),
      q * (a1 - b1) - τ - (q * (a2 - b2) - τ) = q * ((a1 - a2) - (b1 - b2)) := by
    intros; ring
  have hq : ∀ b : Bool, |(if b then (-1 : ℝ) else 1)| = 1 := by
    intro b; cases b <;> simp
  rw [key, abs_mul, hq, one_mul]
  by_cases hej : e = j
  · have hne : (⟨e.val + 1, he⟩ : Fin prm.p) ≠ j := by
      intro h; have h1 := congrArg Fin.val h; have h2 := congrArg Fin.val hej
      simp only at h1; omega
    rw [priv_mu_congr (Function.update S j s1) (Function.update S j s2) Q _ ⟨e.val + 1, he⟩ _
      (by rw [Function.update_of_ne hne, Function.update_of_ne hne])]
    rw [sub_self, zero_sub, abs_neg]
    exact le_trans (priv_mu_sens S Q _ j s1 s2 hn hnb e _) hb
  · rw [priv_mu_congr (Function.update S j s1) (Function.update S j s2) Q _ e _
      (by rw [Function.update_of_ne hej, Function.update_of_ne hej])]
    rw [sub_self, sub_zero]
    exact le_trans (priv_mu_sens S Q _ j s1 s2 hn hnb _ _) hb
lemma priv_phase_ratio (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X)
    (j : Fin prm.p) (s1 s2 : Fin (prm.n j) → X) (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ)
    (hn : 1 ≤ prm.n j) (hnb : PrivLearn.Generic.Neighbors s1 s2) (T : Hist (Comp prm))
    (hTl : T.length ≤ prm.F)
    (hnext : ∀ i (hi : i < T.length), next prm (T.take i) = some (T[i]'hi).1)
    (e : Fin prm.p) (φ : Fin prm.Bmax) :
    vecMeas (prm.F + 1) prm.σ ((proc prm (Function.update S j s1) Q).cons (Sum.inr (e, φ)) T) ≤
      ENNReal.ofReal (Real.exp (3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ)) *
        vecMeas (prm.F + 1) prm.σ
          ((proc prm (Function.update S j s2) Q).cons (Sum.inr (e, φ)) T) := by
  have hσ0 : (0 : ℝ) < prm.σ := by linarith
  have hε : 0 ≤ 3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ := by positivity
  by_cases he : e.val + 1 < prm.p
  swap
  · rw [priv_cons_congr (Function.update S j s1) (Function.update S j s2) Q _ T
      (fun i hi _ η => by unfold resp; simp only [dif_neg he])]
    exact priv_le_exp_mul _ hε _
  by_cases hbin : ∀ i (hi : i < T.length), (T[i]'hi).1 = Sum.inr (e, φ) →
      (T[i]'hi).2 = 0 ∨ (T[i]'hi).2 = 1
  swap
  · have hempty : (proc prm (Function.update S j s1) Q).cons (Sum.inr (e, φ)) T = ∅ := by
      ext η
      simp only [Proc.cons, priv_proc_resp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro H; apply hbin; intro i hi hc
      rw [← H i hi hc, priv_resp_phase _ Q T e φ he i (by omega) (by omega)]
      split_ifs <;> simp
    rw [hempty, measure_empty]; exact bot_le
  have key : ∀ D : (j : Fin prm.p) → Fin (prm.n j) → X,
      (proc prm D Q).cons (Sum.inr (e, φ)) T =
        {η | ∀ m ∈ priv_P T (Sum.inr (e, φ)), (prm.γ * (η 0 : ℝ) ≤
          (fun m : Fin (prm.F + 1) => priv_xv prm D Q T e he m.val) m + prm.γ * (η m : ℝ) ↔
            priv_o T m = true)} := by
    intro D; ext η
    simp only [Proc.cons, priv_proc_resp, Set.mem_ofPred_eq]
    constructor
    · intro H m hm
      obtain ⟨i, hi, hmi, hc⟩ := (priv_mem_P T _ m).mp hm
      have h1 := H i hi hc
      rw [priv_resp_phase D Q T e φ he i (by omega) (by omega)] at h1
      have hi1 : i + 1 < prm.F + 1 := Nat.succ_lt_succ (lt_of_lt_of_le hi hTl)
      have hm' : m = ⟨i + 1, hi1⟩ := Fin.ext hmi
      subst hm'
      rw [priv_o_iff T i hi]
      split_ifs at h1 with hcnd
      · exact ⟨fun _ => h1.symm, fun _ => hcnd⟩
      · refine ⟨fun h => absurd h hcnd, fun h => ?_⟩
        rw [← h1] at h; exact absurd h (by norm_num)
    · intro H i hi hc
      have hm : (⟨i + 1, by omega⟩ : Fin (prm.F + 1)) ∈ priv_P T (Sum.inr (e, φ)) :=
        (priv_mem_P T _ _).mpr ⟨i, hi, rfl, hc⟩
      have h1 := H _ hm
      rw [priv_o_iff T i hi] at h1
      rw [priv_resp_phase D Q T e φ he i (by omega) (by omega)]
      rcases hbin i hi hc with h0 | h0
      · rw [h0] at h1 ⊢
        rw [if_neg]; intro hcnd; exact absurd (h1.mp hcnd) (by norm_num)
      · rw [h0] at h1 ⊢
        rw [if_pos (h1.mpr rfl)]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (prm.F + 1), ∀ m ∈ priv_P T (Sum.inr (e, φ)), m ≠ ℓ →
      priv_o T m = false := by
    by_cases hx : ∃ m ∈ priv_P T (Sum.inr (e, φ)), priv_o T m = true
    · obtain ⟨ℓ, hℓP, hℓo⟩ := hx
      refine ⟨ℓ, fun m hm hne => ?_⟩
      by_contra hmo
      rw [Bool.not_eq_false] at hmo
      obtain ⟨i, hi, hmi, hc⟩ := (priv_mem_P T _ m).mp hm
      obtain ⟨i', hi', hmi', hc'⟩ := (priv_mem_P T _ ℓ).mp hℓP
      have hm' : m = ⟨i + 1, by omega⟩ := Fin.ext hmi
      have hℓ' : ℓ = ⟨i' + 1, by omega⟩ := Fin.ext hmi'
      rw [hm', priv_o_iff T i hi] at hmo
      rw [hℓ', priv_o_iff T i' hi'] at hℓo
      have hne' : i ≠ i' := by
        intro h; apply hne; rw [hm', hℓ']; exact Fin.ext (by simp only; omega)
      rcases Nat.lt_or_gt_of_ne hne' with h | h
      · exact priv_trig_last T hnext (e, φ) i i' hi hi' h hc hc' hmo
      · exact priv_trig_last T hnext (e, φ) i' i hi' hi h hc' hc hℓo
    · refine ⟨0, fun m hm _ => ?_⟩
      by_contra h
      exact hx ⟨m, hm, by simpa using h⟩
  rw [key, key]
  refine aboveThreshold_ratio prm.F prm.σ prm.γ hσ hγ _ (priv_P T (Sum.inr (e, φ))) ?_
    _ _ ?_ (priv_o T) ℓ hℓ
  · intro h
    obtain ⟨i, hi, hmi, _⟩ := (priv_mem_P T _ 0).mp h
    have : (0 : Fin (prm.F + 1)).val = 0 := rfl
    omega
  · intro m _
    exact priv_xv_sens S Q j s1 s2 hγ hn hnb T e he m.val
lemma priv_comp_ratio (S : (j : Fin prm.p) → Fin (prm.n j) → X)
    (Q : List ℤ → StatisticalQuery X)
    (j : Fin prm.p) (s1 s2 : Fin (prm.n j) → X) (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ)
    (hn : 1 ≤ prm.n j) (hnb : PrivLearn.Generic.Neighbors s1 s2) (T : Hist (Comp prm))
    (hTl : T.length ≤ prm.F)
    (hnext : ∀ i (hi : i < T.length), next prm (T.take i) = some (T[i]'hi).1)
    (c : Comp prm) :
    vecMeas (prm.F + 1) prm.σ ((proc prm (Function.update S j s1) Q).cons c T) ≤
      ENNReal.ofReal (Real.exp (3 * (⌈(16 / (prm.n j : ℝ)) / prm.γ⌉₊ : ℝ) / prm.σ)) *
        vecMeas (prm.F + 1) prm.σ ((proc prm (Function.update S j s2) Q).cons c T) := by
  rcases c with t | ⟨e, φ⟩
  · exact priv_ans_ratio S Q j s1 s2 hσ hγ hn hnb T hnext t
  · exact priv_phase_ratio S Q j s1 s2 hσ hγ hn hnb T hTl hnext e φ
def priv_dep (j : Fin prm.p) : Comp prm → Prop
  | Sum.inl _ => j.val = 0
  | Sum.inr (e, φ) =>
    ((e.val = j.val ∧ e.val + 1 < prm.p) ∨ e.val + 1 = j.val) ∧ φ.val < prm.B e.val
lemma priv_irr (S : (j : Fin prm.p) → Fin (prm.n j) → X) (Q : List ℤ → StatisticalQuery X)
    (j : Fin prm.p) (s1 s2 : Fin (prm.n j) → X) (T : Hist (Comp prm))
    (hnext : ∀ i (hi : i < T.length), next prm (T.take i) = some (T[i]'hi).1)
    (c : Comp prm) (hc : ¬ priv_dep j c) :
    (proc prm (Function.update S j s1) Q).cons c T =
      (proc prm (Function.update S j s2) Q).cons c T := by
  apply priv_cons_congr
  intro i hi hci η
  rcases c with t | ⟨e, φ⟩
  · simp only [priv_dep] at hc
    rw [priv_resp_ans, priv_resp_ans]
    split_ifs with hp
    · have hne : (⟨0, hp⟩ : Fin prm.p) ≠ j := fun h => hc (by rw [← h])
      rw [priv_mu_congr (Function.update S j s1) (Function.update S j s2) Q _ ⟨0, hp⟩ _
        (by rw [Function.update_of_ne hne, Function.update_of_ne hne])]
    · rfl
  · simp only [priv_dep, not_and] at hc
    have hnx := priv_next_inr (T.take i) e φ (by rw [hnext i hi, hci])
    by_cases he : e.val + 1 < prm.p
    · have hd := fun h => hc h hnx.2.2.1
      have hej : e ≠ j := fun h => hd (Or.inl ⟨by rw [h], he⟩)
      have hne : (⟨e.val + 1, he⟩ : Fin prm.p) ≠ j := fun h => hd (Or.inr (by rw [← h]))
      unfold resp
      simp only [dif_pos he]
      rw [priv_mu_congr (Function.update S j s1) (Function.update S j s2) Q _ e _
          (by rw [Function.update_of_ne hej, Function.update_of_ne hej]),
        priv_mu_congr (Function.update S j s1) (Function.update S j s2) Q _ ⟨e.val + 1, he⟩ _
          (by rw [Function.update_of_ne hne, Function.update_of_ne hne])]
    · unfold resp; simp only [dif_neg he]
lemma priv_card_phi (b : ℕ) :
    (Finset.univ.filter (fun φ : Fin prm.Bmax => φ.val < b)).card ≤ b := by
  calc _ ≤ (Finset.range b).card :=
        Finset.card_le_card_of_injOn Fin.val (by intro φ hφ; simp at hφ ⊢; exact hφ)
          (by intro a _ b _ h; exact Fin.ext h)
    _ = b := Finset.card_range b
open Classical in
lemma priv_card (j : Fin prm.p) :
    (Finset.univ.filter (priv_dep (prm := prm) j)).card ≤
      (if j.val = 0 then prm.k else 0) + (if 1 ≤ j.val then prm.B (j.val - 1) else 0) +
        (if j.val + 1 < prm.p then prm.B j.val else 0) := by
  have hjp := j.isLt
  let R1 : Finset (Comp prm) := if j.val = 0 then Finset.univ.image Sum.inl else ∅
  let R2 : Finset (Comp prm) := if h : 1 ≤ j.val then
      (Finset.univ.filter (fun φ : Fin prm.Bmax => φ.val < prm.B (j.val - 1))).image
        (fun φ => Sum.inr (⟨j.val - 1, by omega⟩, φ)) else ∅
  let R3 : Finset (Comp prm) := if j.val + 1 < prm.p then
      (Finset.univ.filter (fun φ : Fin prm.Bmax => φ.val < prm.B j.val)).image
        (fun φ => Sum.inr (j, φ)) else ∅
  have hsub : Finset.univ.filter (priv_dep (prm := prm) j) ⊆ R1 ∪ R2 ∪ R3 := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases c with t | ⟨e, φ⟩
    · simp only [priv_dep] at hc
      apply Finset.mem_union_left; apply Finset.mem_union_left
      simp only [R1, if_pos hc]; simp
    · simp only [priv_dep] at hc
      obtain ⟨hc1 | hc1, hφ⟩ := hc
      · apply Finset.mem_union_right
        have hej : e = j := Fin.ext hc1.1
        subst hej
        simp only [R3, if_pos hc1.2]
        exact Finset.mem_image.mpr ⟨φ, by simpa using hφ, rfl⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_right
        have h1 : 1 ≤ j.val := by omega
        simp only [R2, dif_pos h1]
        refine Finset.mem_image.mpr ⟨φ, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [show j.val - 1 = e.val by omega]; exact hφ
        · congr 2; exact Fin.ext (by simp only; omega)
  have c1 : R1.card ≤ (if j.val = 0 then prm.k else 0) := by
    simp only [R1]; split_ifs
    · exact Finset.card_image_le.trans (by simp)
    · simp
  have c2 : R2.card ≤ (if 1 ≤ j.val then prm.B (j.val - 1) else 0) := by
    simp only [R2]; split_ifs
    · exact Finset.card_image_le.trans (priv_card_phi _)
    · simp
  have c3 : R3.card ≤ (if j.val + 1 < prm.p then prm.B j.val else 0) := by
    simp only [R3]; split_ifs
    · exact Finset.card_image_le.trans (priv_card_phi _)
    · simp
  calc _ ≤ (R1 ∪ R2 ∪ R3).card := Finset.card_le_card hsub
    _ ≤ (R1 ∪ R2).card + R3.card := Finset.card_union_le _ _
    _ ≤ R1.card + R2.card + R3.card := by
        have := Finset.card_union_le R1 R2; omega
    _ ≤ _ := by omega
open Classical in
noncomputable def priv_R (j : Fin prm.p) : Finset (Comp prm) :=
  Finset.univ.filter (priv_dep (prm := prm) j)
lemma priv_R_card (j : Fin prm.p) :
    (priv_R j).card ≤
      (if j.val = 0 then prm.k else 0) + (if 1 ≤ j.val then prm.B (j.val - 1) else 0) +
        (if j.val + 1 < prm.p then prm.B j.val else 0) := priv_card j
lemma priv_not_dep_of_not_mem (j : Fin prm.p) (c : Comp prm) (hc : c ∉ priv_R j) :
    ¬ priv_dep j c := by
  intro h; apply hc; unfold priv_R; simp [h]
lemma priv_bound_mono (e0 L : ℝ) (he : 0 ≤ e0) (hL : 0 ≤ L) (a b : ℕ) (hab : a ≤ b) :
    e0 * Real.sqrt (2 * a * L) + a * e0 ^ 2 / 2 ≤ e0 * Real.sqrt (2 * b * L) + b * e0 ^ 2 / 2 := by
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h1 : Real.sqrt (2 * a * L) ≤ Real.sqrt (2 * b * L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) hL)
  have h2 : e0 * Real.sqrt (2 * a * L) ≤ e0 * Real.sqrt (2 * b * L) :=
    mul_le_mul_of_nonneg_left h1 he
  have h3 : (a : ℝ) * e0 ^ 2 / 2 ≤ b * e0 ^ 2 / 2 := by
    have := sq_nonneg e0; nlinarith
  linarith
end PrivRatio
lemma priv_map_apply {C : Type} [Fintype C] {M : ℕ} (σ : ℝ) (P : Proc C M) (F : ℕ)
    (A : Set (Hist C)) :
    Measure.map (fun ω => P.run ω F) (noiseMeas C M σ) A =
      ∑' T, (A ∩ {T | P.Valid F T}).indicator (fun T => ∏ c, vecMeas M σ (P.cons c T)) T := by
  rw [← Measure.tsum_indicator_apply_singleton _ A (MeasurableSpace.measurableSet_top)]
  congr 1; ext T
  by_cases hA : T ∈ A
  · rw [Set.indicator_of_mem hA,
      Measure.map_apply (seed_measurable C M _) (MeasurableSpace.measurableSet_top)]
    by_cases hV : P.Valid F T
    · have hmem : T ∈ A ∩ {T | P.Valid F T} := ⟨hA, hV⟩
      rw [Set.indicator_of_mem hmem]
      exact Proc.run_law σ P F T hV
    · rw [Set.indicator_of_notMem (fun h => hV h.2)]
      have : (fun ω => P.run ω F) ⁻¹' {T} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hV (h ▸ Proc.run_valid P ω F)
      rw [this, measure_empty]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (fun h => hA h.1)]
end HADA
namespace HADA
lemma priv_valid_congr {C : Type} {M : ℕ} (P P' : Proc C M) (n : Hist C → Option C)
    (h1 : P.next = n) (h2 : P'.next = n) (F : ℕ) (T : Hist C) :
    P.Valid F T ↔ P'.Valid F T := by
  unfold Proc.Valid; rw [h1, h2]
lemma priv_cons_of_resp {C : Type} {M : ℕ} (P P' : Proc C M) (c : C)
    (r : Hist C → (Fin M → ℤ) → ℤ) (h1 : P.resp c = r) (h2 : P'.resp c = r) (T : Hist C) :
    P.cons c T = P'.cons c T := by
  ext η; simp only [Proc.cons, Set.mem_ofPred_eq, h1, h2]
lemma priv_map_apply' {C : Type} [Fintype C] {M : ℕ} (σ : ℝ) (P : Proc C M) (F : ℕ)
    (V : Set (Hist C)) (hV : ∀ T, P.Valid F T ↔ T ∈ V) (π : C → Hist C → ENNReal)
    (hπ : ∀ c T, vecMeas M σ (P.cons c T) = π c T) (A : Set (Hist C)) :
    Measure.map (fun ω => P.run ω F) (noiseMeas C M σ) A =
      ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c T) T := by
  rw [priv_map_apply σ P F A]
  have hs : {T | P.Valid F T} = V := Set.ext hV
  rw [hs]; simp only [hπ]
end HADA

set_option autoImplicit false
open MeasureTheory IsRandomnessNecessaryADA.Plain
namespace HADA
theorem block_dp {X : Type} [Fintype X] (prm : Prm) (Q : List ℤ → StatisticalQuery X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (j : Fin prm.p)
    (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ) (hn : 1 ≤ prm.n j)
    (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δ)) +
      compCount prm j * eps0 prm j ^ 2 / 2 ≤ ε) :
    ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors
      (fun s => Measure.map (trans prm (Function.update S j s) Q) (seedMeas prm)) ε δ := by
  have := vecMeas_isProb (prm.F + 1) prm.σ
  have : IsProbabilityMeasure (seedMeas prm) := noiseMeas_isProb (Comp prm) (prm.F + 1) prm.σ
  have : IsProbabilityMeasure (noiseMeas (Comp prm) (prm.F + 1) prm.σ) :=
    noiseMeas_isProb (Comp prm) (prm.F + 1) prm.σ
  intro s s' hnb A _
  let Dat : Bool → (j : Fin prm.p) → Fin (prm.n j) → X :=
    fun b => Function.update S j (cond b s' s)
  let π : Comp prm → Bool → Hist (Comp prm) → ENNReal :=
    fun c b T => vecMeas (prm.F + 1) prm.σ ((proc prm (Dat b) Q).cons c T)
  let V : Set (Hist (Comp prm)) := {T | (proc prm S Q).Valid prm.F T}
  let Pb : (Comp prm → Bool) → Proc (Comp prm) (prm.F + 1) :=
    fun b => ⟨next prm, fun c => resp prm (Dat (b c)) Q c⟩
  have hVb : ∀ (b : Comp prm → Bool) T, (Pb b).Valid prm.F T ↔ T ∈ V := fun b T =>
    priv_valid_congr (Pb b) (proc prm S Q) (next prm) rfl rfl prm.F T
  have hπb : ∀ (b : Comp prm → Bool) c T,
      vecMeas (prm.F + 1) prm.σ ((Pb b).cons c T) = π c (b c) T := fun b c T =>
    congrArg (vecMeas (prm.F + 1) prm.σ) (priv_cons_of_resp (Pb b) (proc prm (Dat (b c)) Q) c
      (resp prm (Dat (b c)) Q c) rfl rfl T)
  have hsum : ∀ b : Comp prm → Bool, ∑' T, V.indicator (fun T => ∏ c, π c (b c) T) T = 1 := by
    intro b
    have h := priv_map_apply' prm.σ (Pb b) prm.F V (hVb b) (fun c T => π c (b c) T) (hπb b)
      Set.univ
    rw [Set.univ_inter] at h
    rw [← h, Measure.map_apply (seed_measurable _ _ _) MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have hVf : ∀ (D : (j : Fin prm.p) → Fin (prm.n j) → X) T,
      (proc prm D Q).Valid prm.F T ↔ T ∈ V := fun D T =>
    priv_valid_congr (proc prm D Q) (proc prm S Q) (next prm) rfl rfl prm.F T
  have hL : Measure.map (trans prm (Function.update S j s) Q) (seedMeas prm) A =
      ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c false T) T :=
    priv_map_apply' prm.σ (proc prm (Function.update S j s) Q) prm.F V (hVf _)
      (fun c T => π c false T) (fun c T => rfl) A
  have hR : Measure.map (trans prm (Function.update S j s') Q) (seedMeas prm) A =
      ∑' T, (A ∩ V).indicator (fun T => ∏ c, π c true T) T :=
    priv_map_apply' prm.σ (proc prm (Function.update S j s') Q) prm.F V (hVf _)
      (fun c T => π c true T) (fun c T => rfl) A
  show Measure.map (trans prm (Function.update S j s) Q) (seedMeas prm) A ≤
    ENNReal.ofReal (Real.exp ε) * Measure.map (trans prm (Function.update S j s') Q)
      (seedMeas prm) A + ENNReal.ofReal δ
  rw [hL, hR]
  have hσ0 : (0 : ℝ) < prm.σ := by linarith
  have hε0 : 0 ≤ eps0 prm j := by unfold eps0; positivity
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1.le)
  have hcard : (priv_R j).card ≤ compCount prm j := priv_R_card j
  refine compose (priv_R j) (eps0 prm j) ε δ hε0 hδ0 hδ1 ?_ V π (fun c b T => prob_le_one) ?_ ?_ hsum A
  · refine le_trans ?_ hε
    have := priv_bound_mono (eps0 prm j) (Real.log (1 / δ)) hε0 hlog _ _ hcard
    exact this
  · intro c hc T hT
    have hc' : ¬ priv_dep j c := priv_not_dep_of_not_mem j c hc
    exact congrArg (vecMeas (prm.F + 1) prm.σ) (priv_irr S Q j s' s T hT.2.1 c hc')
  · intro c _ T hT
    exact ⟨priv_comp_ratio S Q j s' s hσ hγ hn (priv_nb_symm hnb) T hT.1 hT.2.1 c,
      priv_comp_ratio S Q j s s' hσ hγ hn hnb T hT.1 hT.2.1 c⟩
end HADA

open MeasureTheory IsRandomnessNecessaryADA.Plain
open HADA
theorem solution {X : Type} [Fintype X] (prm : Prm) (Q : List ℤ → StatisticalQuery X)
    (S : (j : Fin prm.p) → Fin (prm.n j) → X) (j : Fin prm.p)
    (hσ : 1 ≤ prm.σ) (hγ : 0 < prm.γ) (hn : 1 ≤ prm.n j)
    (δ ε : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε : eps0 prm j * Real.sqrt (2 * compCount prm j * Real.log (1 / δ)) +
      compCount prm j * eps0 prm j ^ 2 / 2 ≤ ε) :
    ContinualCounting.IsApproxDP PrivLearn.Generic.Neighbors
      (fun s => Measure.map (trans prm (Function.update S j s) Q) (seedMeas prm)) ε δ := @HADA.block_dp X _ prm Q S j hσ hγ hn δ ε hδ0 hδ1 hε
