-- Prove2me | solution 1 for PutermanMDP.TotalReward.minimal_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:11:04.047525+00:00
-- url     : https://prove2.me/submissions/2e8df07f-41f6-4a54-9909-e51541fc3f4b

import Mathlib
import Definitions.hex_e2.hex_37.Def_PutermanMDP_TotalReward_Model
import Definitions.hex_c0.hex_5f.Def_PutermanMDP_TotalReward_Bellman
import Theorems.hex_de.hex_e3.Thm_PutermanMDP_TotalReward_supersolution_bound

open scoped ENNReal NNReal
open PutermanMDP.TotalReward


theorem s225_bind_congr_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, zero_mul, zero_mul]

section Disint
variable {S : Type*} {B : S → Type*}

theorem s225_marg_apply (ν : PMF (Σ s, B s)) (s : S) :
    (ν.map Sigma.fst) s = ∑' b, ν ⟨s, b⟩ := by
  rw [PMF.map_apply, ENNReal.tsum_sigma']
  rw [tsum_eq_single s]
  · simp
  · intro s' hs'
    apply ENNReal.tsum_eq_zero.mpr
    intro b
    rw [if_neg]
    exact fun h => hs' h.symm

noncomputable def s225_cond [∀ s, Nonempty (B s)] (ν : PMF (Σ s, B s)) (s : S) : PMF (B s) :=
  if h : ∑' b, ν ⟨s, b⟩ = 0 then PMF.pure (Classical.arbitrary _)
  else PMF.normalize (fun b => ν ⟨s, b⟩) h (by
    rw [← s225_marg_apply]; exact PMF.apply_ne_top _ _)

theorem s225_disint [∀ s, Nonempty (B s)] (ν : PMF (Σ s, B s)) :
    ν = (ν.map Sigma.fst).bind (fun s => (s225_cond ν s).map (Sigma.mk s)) := by
  ext ⟨s0, b0⟩
  have key1 : ((s225_cond ν s0).map (Sigma.mk s0)) ⟨s0, b0⟩ = s225_cond ν s0 b0 := by
    rw [PMF.map_apply, tsum_eq_single b0]
    · exact if_pos rfl
    · intro c hc; exact if_neg (fun he => hc (sigma_mk_injective he).symm)
  have key2 : ∀ s, s ≠ s0 → ((s225_cond ν s).map (Sigma.mk s)) ⟨s0, b0⟩ = 0 := by
    intro s hs
    rw [PMF.map_apply]
    exact ENNReal.tsum_eq_zero.mpr (fun c => if_neg (fun he => hs (congrArg Sigma.fst he).symm))
  rw [PMF.bind_apply, tsum_eq_single s0]
  · rw [key1, s225_marg_apply]
    unfold s225_cond
    split_ifs with h
    · have : ν ⟨s0, b0⟩ ≤ ∑' b, ν ⟨s0, b⟩ := ENNReal.le_tsum (f := fun b => ν ⟨s0, b⟩) b0
      rw [h] at this ⊢
      rw [zero_mul]; exact le_antisymm this bot_le
    · rw [PMF.normalize_apply]
      have hT : ∑' b, ν ⟨s0, b⟩ ≠ ⊤ := by
        rw [← s225_marg_apply]; exact PMF.apply_ne_top _ _
      rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel h hT, mul_one]
  · intro s hs
    rw [key2 s hs, mul_zero]
end Disint

theorem s225_tsum_map {α β : Type*} (p : PMF α) (f : α → β) (G : β → ℝ≥0∞) :
    ∑' b, (p.map f) b * G b = ∑' a, p a * G (f a) := by
  classical
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [tsum_eq_single (f a)]
  · rw [if_pos rfl]
  · intro b hb; rw [if_neg hb, zero_mul]

theorem s225_tsum_bind {α β : Type*} (p : PMF α) (f : α → PMF β) (G : β → ℝ≥0∞) :
    ∑' b, (p.bind f) b * G b = ∑' a, p a * ∑' b, f a b * G b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro a
  apply tsum_congr; intro b
  ring

section MDP
variable {S : Type*} {A : S → Type*} (M : Model S A)

noncomputable def s225_sig (π : HRPolicy S A) (s : S) (n : ℕ) : PMF (Sigma A) :=
  (historyLaw M π s n).bind (fun h => (π h).map (Sigma.mk h.2))

theorem s225_acc_eq (π : HRPolicy S A) (s : S) (g : (t : S) → A t → ℝ≥0∞) :
    accumulated M π s g = ∑' n, ∑' x, s225_sig M π s n x * g x.1 x.2 := by
  unfold accumulated
  apply tsum_congr; intro n
  unfold s225_sig
  rw [s225_tsum_bind]
  apply tsum_congr; intro h
  rw [s225_tsum_map, ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro a
  ring

theorem s225_succ_snd (π : HRPolicy S A) (s : S) (n : ℕ) :
    (historyLaw M π s (n + 1)).map Prod.snd =
      (s225_sig M π s n).bind (fun x => M.transition x.1 x.2) := by
  rw [historyLaw]
  unfold s225_sig
  rw [PMF.map_bind, PMF.bind_bind]
  congr 1; funext h
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext a
  rw [PMF.map_bind]
  simp only [PMF.pure_map, Function.comp_apply]
  exact PMF.bind_pure _

theorem s225_fst_marg (π : HRPolicy S A) (s : S) (n : ℕ) :
    (s225_sig M π s n).map Sigma.fst = (historyLaw M π s n).map Prod.snd := by
  unfold s225_sig
  rw [PMF.map_bind]
  show _ = (historyLaw M π s n).bind (fun h => PMF.pure h.2)
  congr 1; funext h
  rw [PMF.map_comp]
  exact PMF.map_const _ _

theorem s225_length (π : HRPolicy S A) (s : S) :
    ∀ n, ∀ h ∈ (historyLaw M π s n).support, h.1.length = n := by
  intro n
  induction n with
  | zero =>
    intro h hh
    have hh' : h ∈ (PMF.pure (([] : List (Sigma A)), s)).support := hh
    rw [PMF.mem_support_pure_iff] at hh'
    subst hh'; rfl
  | succ n ih =>
    intro h hh
    have hh' : h ∈ ((historyLaw M π s n).bind fun h =>
      (π h).bind fun a => (M.transition h.2 a).bind fun t =>
        PMF.pure (h.1 ++ [⟨h.2, a⟩], t)).support := hh
    obtain ⟨h', hh'', h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hh'
    obtain ⟨a, _, h3⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    obtain ⟨j, _, h4⟩ := (PMF.mem_support_bind_iff _ _ _).mp h3
    rw [PMF.mem_support_pure_iff] at h4
    subst h4
    simp [ih h' hh'']

theorem s225_sig_markov (π' : MRPolicy S A) (s : S) (n : ℕ) :
    s225_sig M (markovPolicy π') s n =
      ((historyLaw M (markovPolicy π') s n).map Prod.snd).bind
        (fun j => (π' n j).map (Sigma.mk j)) := by
  unfold s225_sig
  rw [PMF.bind_map]
  apply s225_bind_congr_support
  intro h hh
  have hl := s225_length M (markovPolicy π') s n h hh
  show (π' h.1.length h.2).map _ = _
  rw [hl]; rfl

theorem s225_markov_main [∀ s, Nonempty (A s)] (s : S) (π : HRPolicy S A) :
    ∃ π' : MRPolicy S A, ∀ n, s225_sig M (markovPolicy π') s n = s225_sig M π s n := by
  let π' : MRPolicy S A := fun n j => s225_cond (s225_sig M π s n) j
  have hsig : ∀ n, (historyLaw M (markovPolicy π') s n).map Prod.snd =
      (historyLaw M π s n).map Prod.snd →
      s225_sig M (markovPolicy π') s n = s225_sig M π s n := by
    intro n hn
    rw [s225_sig_markov, hn, ← s225_fst_marg]
    exact (s225_disint _).symm
  have hmarg : ∀ n, (historyLaw M (markovPolicy π') s n).map Prod.snd =
      (historyLaw M π s n).map Prod.snd := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [s225_succ_snd, s225_succ_snd, hsig n ih]
  exact ⟨π', fun n => hsig n (hmarg n)⟩
end MDP

namespace VIaux

theorem ereal_add_le_iff (r : ℝ) (X Y : ℝ≥0∞) :
    (r : EReal) + (X : EReal) ≤ (Y : EReal) ↔
      ENNReal.ofReal r + X ≤ Y + ENNReal.ofReal (-r) := by
  by_cases hY : Y = ⊤
  · subst hY; simp
  by_cases hX : X = ⊤
  · subst hX
    have h1 : (r : EReal) + ((⊤ : ℝ≥0∞) : EReal) = ⊤ := by
      rw [EReal.coe_ennreal_top]; exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)
    rw [h1, top_le_iff, EReal.coe_ennreal_eq_top_iff]
    simp [hY, ENNReal.add_eq_top]
  lift X to ℝ≥0 using hX with x
  lift Y to ℝ≥0 using hY with y
  have ex : ((x : ℝ≥0∞) : EReal) = ((x : ℝ) : EReal) := rfl
  have ey : ((y : ℝ≥0∞) : EReal) = ((y : ℝ) : EReal) := rfl
  rw [ex, ey, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [← ENNReal.toReal_le_toReal (by simp) (by simp)]
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.coe_toReal, ENNReal.toReal_ofReal']
  constructor
  · intro h
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_left (by linarith)]; linarith
    · rw [max_eq_left hr, max_eq_right (by linarith)]; linarith
  · intro h
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_left (by linarith)] at h; linarith
    · rw [max_eq_left hr, max_eq_right (by linarith)] at h; linarith

theorem neg_coe_toENNReal (x : ℝ≥0∞) : (-(x : EReal)).toENNReal = 0 :=
  EReal.toENNReal_of_nonpos (by rw [EReal.neg_le, neg_zero]; exact EReal.coe_ennreal_nonneg _)

theorem tv_coe {S : Type*} (p : PMF S) (w : S → ℝ≥0∞) :
    transitionValue p (fun t => (w t : EReal)) = ((∑' t, p t * w t : ℝ≥0∞) : EReal) := by
  unfold transitionValue
  simp only [EReal.toENNReal_coe, neg_coe_toENNReal, mul_zero, tsum_zero,
    EReal.coe_ennreal_zero, sub_zero]

variable {S : Type*} {A : S → Type*}

theorem bellman_coe (M : Model S A) (w : S → ℝ≥0∞) (s : S) :
    bellman M (fun t => (w t : EReal)) s =
      ⨆ a : A s, (M.reward s a : EReal) + ((∑' t, M.transition s a t * w t : ℝ≥0∞) : EReal) := by
  unfold bellman
  simp only [tv_coe]

theorem bellman_le_coe (M : Model S A) (w : S → ℝ≥0∞) (s : S) (c : ℝ≥0∞) :
    bellman M (fun t => (w t : EReal)) s ≤ (c : EReal) ↔
      ∀ a : A s, ENNReal.ofReal (M.reward s a) + ∑' t, M.transition s a t * w t ≤
        c + ENNReal.ofReal (-M.reward s a) := by
  rw [bellman_coe, iSup_le_iff]
  simp only [ereal_add_le_iff]

theorem bellman_mono (M : Model S A) (w w' : S → ℝ≥0∞) (h : w ≤ w') :
    bellman M (fun t => (w t : EReal)) ≤ bellman M (fun t => (w' t : EReal)) := by
  intro s
  rw [bellman_coe, bellman_coe]
  apply iSup_mono
  intro a
  gcongr
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (h t))

theorem bellman_nonneg (M : Model S A) (h0 : ∀ s : S, ∃ a : A s, 0 ≤ M.reward s a)
    (w : S → ℝ≥0∞) (s : S) : 0 ≤ bellman M (fun t => (w t : EReal)) s := by
  rw [bellman_coe]
  obtain ⟨a, ha⟩ := h0 s
  refine le_trans ?_ (le_iSup _ a)
  exact add_nonneg (EReal.coe_nonneg.mpr ha) (EReal.coe_ennreal_nonneg _)

theorem coe_toENNReal_fun (v : S → EReal) (hv : ∀ s, 0 ≤ v s) :
    v = fun t => ((v t).toENNReal : EReal) := by
  funext t; exact (EReal.coe_toENNReal (hv t)).symm

theorem vi_nonneg (M : Model S A) (h0 : ∀ s : S, ∃ a : A s, 0 ≤ M.reward s a) :
    ∀ n s, 0 ≤ valueIterate M n s := by
  intro n
  induction n with
  | zero => intro s; exact le_refl _
  | succ n ih =>
    intro s
    show 0 ≤ bellman M (valueIterate M n) s
    rw [coe_toENNReal_fun _ ih]
    exact bellman_nonneg M h0 _ s

theorem tsum_iSup_mono {T : Type*} (f : ℕ → T → ℝ≥0∞) (hf : ∀ t, Monotone (fun n => f n t)) :
    ∑' t, ⨆ n, f n t = ⨆ n, ∑' t, f n t := by
  rw [ENNReal.tsum_eq_iSup_sum]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm]
  congr 1; funext F
  exact ENNReal.finsetSum_iSup_of_monotone hf

/-- Reduction of value iteration to the minimal-solution property and the
supersolution comparison. -/
theorem vi_of_minimal [Countable S] [Nonempty S] [∀ s, Countable (A s)] [∀ s, Nonempty (A s)]
    (M : Model S A) (hM : PositiveBounded M)
    (hfix : InVPlus (optimalValue M) ∧ bellman M (optimalValue M) = optimalValue M)
    (hsup : ∀ v : S → EReal, InVPlus v → bellman M v ≤ v → optimalValue M ≤ v) :
    (∀ n : ℕ, InVPlus (valueIterate M n)) ∧
    ∀ s : S, ∃ l : ℝ, optimalValue M s = (l : EReal) ∧
      Monotone (fun n : ℕ => valueIterate M n s) ∧
      Filter.Tendsto (fun n : ℕ => valueIterate M n s) Filter.atTop (nhds (l : EReal)) := by
  obtain ⟨hV, hfixeq⟩ := hfix
  set V : S → ℝ≥0∞ := fun s => (optimalValue M s).toENNReal with hVdef
  have hVe : optimalValue M = fun t => (V t : EReal) := coe_toENNReal_fun _ (fun s => (hV s).1)
  have hVtop : ∀ s, V s ≠ ⊤ := fun s => EReal.toENNReal_ne_top_iff.mpr (hV s).2.ne
  have hnn := vi_nonneg M hM.2
  set u : ℕ → S → ℝ≥0∞ := fun n s => (valueIterate M n s).toENNReal with hudef
  have hue : ∀ n, valueIterate M n = fun t => (u n t : EReal) :=
    fun n => coe_toENNReal_fun _ (hnn n)
  have hsucc : ∀ n, valueIterate M (n + 1) = bellman M (fun t => (u n t : EReal)) := by
    intro n; rw [← hue n]; rfl
  -- iterates below the optimum
  have hle : ∀ n, u n ≤ V := by
    intro n
    induction n with
    | zero => intro s; simp [hudef, valueIterate]
    | succ n ih =>
      intro s
      have h1 : (u (n + 1) s : EReal) ≤ (V s : EReal) := by
        have := bellman_mono M _ _ ih s
        rw [← hsucc n, ← hVe, hfixeq, hue (n + 1)] at this
        rw [hVe] at this
        exact this
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h1
  -- monotone
  have hmono : ∀ s, Monotone (fun n => u n s) := by
    have : ∀ n, u n ≤ u (n + 1) := by
      intro n
      induction n with
      | zero => intro s; simp [hudef, valueIterate]
      | succ n ih =>
        intro s
        have := bellman_mono M _ _ ih s
        rw [← hsucc n, ← hsucc (n + 1), hue (n + 1), hue (n + 2)] at this
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp this
    intro s
    exact monotone_nat_of_le_succ (fun n => this n s)
  set U : S → ℝ≥0∞ := fun s => ⨆ n, u n s with hUdef
  have hUV : U ≤ V := fun s => iSup_le (fun n => hle n s)
  -- U is a supersolution
  have hsuper : bellman M (fun t => (U t : EReal)) ≤ fun t => (U t : EReal) := by
    intro s
    rw [bellman_le_coe]
    intro a
    have hT : ∑' t, M.transition s a t * U t = ⨆ n, ∑' t, M.transition s a t * u n t := by
      simp only [hUdef, ENNReal.mul_iSup]
      apply tsum_iSup_mono
      intro t i j hij
      exact mul_le_mul' le_rfl (hmono t hij)
    rw [hT, ENNReal.add_iSup]
    apply iSup_le
    intro n
    have h1 : bellman M (fun t => (u n t : EReal)) s ≤ (u (n + 1) s : EReal) := by
      rw [← hsucc n, hue (n + 1)]
    rw [bellman_le_coe] at h1
    refine le_trans (h1 a) ?_
    gcongr
    exact le_iSup (fun n => u n s) (n + 1)
  have hUin : InVPlus (fun t => (U t : EReal)) := by
    intro s
    refine ⟨EReal.coe_ennreal_nonneg _, ?_⟩
    exact lt_top_iff_ne_top.mpr (fun h => (lt_of_le_of_lt (hUV s) (hVtop s).lt_top).ne (EReal.coe_ennreal_eq_top_iff.mp h))
  have hVU : V ≤ U := by
    intro s
    have := hsup _ hUin hsuper s
    rw [hVe] at this
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp this
  refine ⟨?_, ?_⟩
  · intro n s
    rw [hue n]
    refine ⟨EReal.coe_ennreal_nonneg _, ?_⟩
    exact lt_top_iff_ne_top.mpr (fun h => (lt_of_le_of_lt (hle n s) (hVtop s).lt_top).ne (EReal.coe_ennreal_eq_top_iff.mp h))
  · intro s
    refine ⟨(V s).toReal, ?_, ?_, ?_⟩
    · rw [hVe]; exact (EReal.coe_ennreal_toReal (hVtop s)).symm
    · intro i j hij
      simp only [hue]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmono s hij)
    · have h1 : Filter.Tendsto (fun n => u n s) Filter.atTop (nhds (U s)) :=
        tendsto_atTop_iSup (hmono s)
      have h2 := (continuous_coe_ennreal_ereal.tendsto _).comp h1
      have h3 : ((V s).toReal : EReal) = ((U s : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_toReal (hVtop s), le_antisymm (hVU s) (hUV s)]
      rw [h3]
      convert h2 using 1
      funext n
      simp only [Function.comp_apply, hue]

end VIaux

namespace MSaux
open VIaux

theorem fix_of_sub {S : Type*} {A : S → Type*}
    [Countable S] [Nonempty S] [∀ s, Countable (A s)] [∀ s, Nonempty (A s)]
    (M : Model S A) (hM : PositiveBounded M)
    (hV : InVPlus (optimalValue M)) (hsub : bellman M (optimalValue M) ≤ optimalValue M)
    (hsup : ∀ v : S → EReal, InVPlus v → bellman M v ≤ v → optimalValue M ≤ v) :
    bellman M (optimalValue M) = optimalValue M := by
  set V : S → ℝ≥0∞ := fun s => (optimalValue M s).toENNReal with hVdef
  have hVe : optimalValue M = fun t => (V t : EReal) := coe_toENNReal_fun _ (fun s => (hV s).1)
  have hVtop : ∀ s, V s ≠ ⊤ := fun s => EReal.toENNReal_ne_top_iff.mpr (hV s).2.ne
  have hnn := vi_nonneg M hM.2
  set u : ℕ → S → ℝ≥0∞ := fun n s => (valueIterate M n s).toENNReal with hudef
  have hue : ∀ n, valueIterate M n = fun t => (u n t : EReal) :=
    fun n => coe_toENNReal_fun _ (hnn n)
  have hsucc : ∀ n, valueIterate M (n + 1) = bellman M (fun t => (u n t : EReal)) := by
    intro n; rw [← hue n]; rfl
  have hle : ∀ n, u n ≤ V := by
    intro n
    induction n with
    | zero => intro s; simp [hudef, valueIterate]
    | succ n ih =>
      intro s
      have h1 : (u (n + 1) s : EReal) ≤ (V s : EReal) := by
        have h0 : bellman M (fun t => (V t : EReal)) ≤ fun t => (V t : EReal) := by
          rw [← hVe]; exact hsub
        have := le_trans (bellman_mono M _ _ ih s) (h0 s)
        rw [← hsucc n, hue (n + 1)] at this
        exact this
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h1
  have hmono : ∀ s, Monotone (fun n => u n s) := by
    have : ∀ n, u n ≤ u (n + 1) := by
      intro n
      induction n with
      | zero => intro s; simp [hudef, valueIterate]
      | succ n ih =>
        intro s
        have := bellman_mono M _ _ ih s
        rw [← hsucc n, ← hsucc (n + 1), hue (n + 1), hue (n + 2)] at this
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp this
    intro s
    exact monotone_nat_of_le_succ (fun n => this n s)
  set U : S → ℝ≥0∞ := fun s => ⨆ n, u n s with hUdef
  have hUV : U ≤ V := fun s => iSup_le (fun n => hle n s)
  have hsuper : bellman M (fun t => (U t : EReal)) ≤ fun t => (U t : EReal) := by
    intro s
    rw [bellman_le_coe]
    intro a
    have hT : ∑' t, M.transition s a t * U t = ⨆ n, ∑' t, M.transition s a t * u n t := by
      simp only [hUdef, ENNReal.mul_iSup]
      apply tsum_iSup_mono
      intro t i j hij
      exact mul_le_mul' le_rfl (hmono t hij)
    rw [hT, ENNReal.add_iSup]
    apply iSup_le
    intro n
    have h1 : bellman M (fun t => (u n t : EReal)) s ≤ (u (n + 1) s : EReal) := by
      rw [← hsucc n, hue (n + 1)]
    rw [bellman_le_coe] at h1
    refine le_trans (h1 a) ?_
    gcongr
    exact le_iSup (fun n => u n s) (n + 1)
  have hUin : InVPlus (fun t => (U t : EReal)) := by
    intro s
    refine ⟨EReal.coe_ennreal_nonneg _, ?_⟩
    exact lt_top_iff_ne_top.mpr (fun h => (lt_of_le_of_lt (hUV s) (hVtop s).lt_top).ne
      (EReal.coe_ennreal_eq_top_iff.mp h))
  have hVU : V ≤ U := by
    intro s
    have := hsup _ hUin hsuper s
    rw [hVe] at this
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp this
  apply le_antisymm hsub
  intro s
  rw [hVe]
  have hb0 : 0 ≤ bellman M (fun t => (V t : EReal)) s := bellman_nonneg M hM.2 V s
  rw [← EReal.coe_toENNReal hb0]
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  refine le_trans (hVU s) (iSup_le fun n => ?_)
  have h2 : (u n s : EReal) ≤ bellman M (fun t => (V t : EReal)) s := by
    cases n with
    | zero => simp [hudef, valueIterate]; exact hb0
    | succ n =>
      have := bellman_mono M _ _ (hle n) s
      rw [← hsucc n, hue (n + 1)] at this
      exact this
  have h3 := EReal.toENNReal_le_toENNReal h2
  rwa [EReal.toENNReal_coe] at h3

/-! ### State–action flows -/

section Flow
variable {S : Type*} {A : S → Type*} (M : Model S A)

/-- A sequence of state–action laws that is consistent with the transition law
and starts at `s`. -/
def Consistent (s : S) (μ : ℕ → PMF (Sigma A)) : Prop :=
  (μ 0).map Sigma.fst = PMF.pure s ∧
  ∀ n, (μ (n + 1)).map Sigma.fst = (μ n).bind (fun x => M.transition x.1 x.2)

noncomputable def flowAcc (μ : ℕ → PMF (Sigma A)) (g : (t : S) → A t → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, ∑' x, μ n x * g x.1 x.2

theorem sig_consistent (π : HRPolicy S A) (s : S) : Consistent M s (s225_sig M π s) := by
  refine ⟨?_, ?_⟩
  · rw [s225_fst_marg]
    show (PMF.pure (([] : List (Sigma A)), s)).map Prod.snd = _
    rw [PMF.pure_map]
  · intro n
    rw [s225_fst_marg, s225_succ_snd]

theorem realize [∀ s, Nonempty (A s)] (s : S) (μ : ℕ → PMF (Sigma A)) (hμ : Consistent M s μ) :
    ∃ π' : MRPolicy S A, ∀ n, s225_sig M (markovPolicy π') s n = μ n := by
  let π' : MRPolicy S A := fun n j => s225_cond (μ n) j
  have hsig : ∀ n, (historyLaw M (markovPolicy π') s n).map Prod.snd = (μ n).map Sigma.fst →
      s225_sig M (markovPolicy π') s n = μ n := by
    intro n hn
    rw [s225_sig_markov, hn]
    exact (s225_disint _).symm
  have hmarg : ∀ n, (historyLaw M (markovPolicy π') s n).map Prod.snd = (μ n).map Sigma.fst := by
    intro n
    induction n with
    | zero =>
      rw [hμ.1]
      show (PMF.pure (([] : List (Sigma A)), s)).map Prod.snd = _
      rw [PMF.pure_map]
    | succ n ih =>
      rw [s225_succ_snd, hsig n ih, hμ.2 n]
  exact ⟨π', fun n => hsig n (hmarg n)⟩

theorem acc_eq_flow (π : HRPolicy S A) (s : S) (g : (t : S) → A t → ℝ≥0∞) :
    accumulated M π s g = flowAcc (s225_sig M π s) g := s225_acc_eq M π s g

/-- Mixtures of consistent flows. -/
theorem mix_consistent (s : S) (W : PMF ℕ) (μ : ℕ → ℕ → PMF (Sigma A))
    (h : ∀ k, Consistent M s (μ k)) :
    Consistent M s (fun n => W.bind (fun k => μ k n)) := by
  refine ⟨?_, ?_⟩
  · show (W.bind fun k => μ k 0).map Sigma.fst = _
    rw [PMF.map_bind]
    have h0 : ∀ k, (μ k 0).map Sigma.fst = PMF.pure s := fun k => (h k).1
    simp_rw [h0]
    exact PMF.bind_const _ _
  · intro n
    show (W.bind fun k => μ k (n + 1)).map Sigma.fst = (W.bind fun k => μ k n).bind _
    rw [PMF.map_bind, PMF.bind_bind]
    have h1 : ∀ k, (μ k (n + 1)).map Sigma.fst = (μ k n).bind (fun x => M.transition x.1 x.2) :=
      fun k => (h k).2 n
    simp_rw [h1]

theorem mix_acc (W : PMF ℕ) (μ : ℕ → ℕ → PMF (Sigma A)) (g : (t : S) → A t → ℝ≥0∞) :
    flowAcc (fun n => W.bind (fun k => μ k n)) g = ∑' k, W k * flowAcc (μ k) g := by
  unfold flowAcc
  have e : ∀ n, ∑' x, (W.bind fun k => μ k n) x * g x.1 x.2 =
      ∑' k, W k * ∑' x, μ k n x * g x.1 x.2 :=
    fun n => s225_tsum_bind W (fun k => μ k n) (fun x => g x.1 x.2)
  rw [tsum_congr e]
  rw [ENNReal.tsum_comm]
  apply tsum_congr; intro k
  rw [ENNReal.tsum_mul_left]

/-- Concatenation: first action `a` at `s`, then a flow from the successor state. -/
noncomputable def catFlow (s : S) (a : A s) (ν : S → ℕ → PMF (Sigma A)) : ℕ → PMF (Sigma A)
  | 0 => PMF.pure ⟨s, a⟩
  | n + 1 => (M.transition s a).bind (fun t => ν t n)

theorem cat_consistent (s : S) (a : A s) (ν : S → ℕ → PMF (Sigma A))
    (h : ∀ t, Consistent M t (ν t)) : Consistent M s (catFlow M s a ν) := by
  refine ⟨?_, ?_⟩
  · show (PMF.pure (⟨s, a⟩ : Sigma A)).map Sigma.fst = _
    rw [PMF.pure_map]
  · intro n
    cases n with
    | zero =>
      show ((M.transition s a).bind (fun t => ν t 0)).map Sigma.fst =
        (PMF.pure (⟨s, a⟩ : Sigma A)).bind _
      rw [PMF.map_bind, PMF.pure_bind]
      have h0 : ∀ t, (ν t 0).map Sigma.fst = PMF.pure t := fun t => (h t).1
      simp_rw [h0]
      exact PMF.bind_pure _
    | succ n =>
      show ((M.transition s a).bind (fun t => ν t (n + 1))).map Sigma.fst =
        ((M.transition s a).bind (fun t => ν t n)).bind _
      rw [PMF.map_bind, PMF.bind_bind]
      have h1 : ∀ t, (ν t (n + 1)).map Sigma.fst = (ν t n).bind (fun x => M.transition x.1 x.2) :=
        fun t => (h t).2 n
      simp_rw [h1]

theorem cat_acc (s : S) (a : A s) (ν : S → ℕ → PMF (Sigma A)) (g : (t : S) → A t → ℝ≥0∞) :
    flowAcc (catFlow M s a ν) g = g s a + ∑' t, M.transition s a t * flowAcc (ν t) g := by
  unfold flowAcc
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · show ∑' x, (PMF.pure (⟨s, a⟩ : Sigma A)) x * g x.1 x.2 = _
    rw [tsum_eq_single (⟨s, a⟩ : Sigma A)]
    · simp
    · intro x hx; rw [PMF.pure_apply_of_ne _ _ hx, zero_mul]
  · show ∑' n, ∑' x, ((M.transition s a).bind (fun t => ν t n)) x * g x.1 x.2 = _
    have e : ∀ n, ∑' x, ((M.transition s a).bind (fun t => ν t n)) x * g x.1 x.2 =
        ∑' t, M.transition s a t * ∑' x, ν t n x * g x.1 x.2 :=
      fun n => s225_tsum_bind _ (fun t => ν t n) (fun x => g x.1 x.2)
    rw [tsum_congr e]
    rw [ENNReal.tsum_comm]
    apply tsum_congr; intro t
    rw [ENNReal.tsum_mul_left]

end Flow

/-! ### Extended-real arithmetic helpers -/

theorem sub_eq_real (P N : ℝ≥0∞) (hP : P ≠ ⊤) (hN : N ≠ ⊤) :
    (P : EReal) - (N : EReal) = ((P.toReal - N.toReal : ℝ) : EReal) := by
  rw [← EReal.coe_ennreal_toReal hP, ← EReal.coe_ennreal_toReal hN, ← EReal.coe_sub]

theorem lt_sub_imp (P N : ℝ≥0∞) (hP : P ≠ ⊤) (c : ℝ) (h : (c : EReal) < (P : EReal) - (N : EReal)) :
    ENNReal.ofReal c ≤ P := by
  by_cases hN : N = ⊤
  · rw [hN, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact absurd h (not_lt_bot)
  · rw [sub_eq_real P N hP hN, EReal.coe_lt_coe_iff] at h
    rw [ENNReal.ofReal_le_iff_le_toReal hP]
    linarith [ENNReal.toReal_nonneg (a := N)]

theorem choose_imp (V P N : ℝ≥0∞) (hV : V ≠ ⊤) (hP : P ≠ ⊤) (ε : ℝ≥0)
    (h : ((V.toReal - ε : ℝ) : EReal) < (P : EReal) - (N : EReal)) :
    V + N ≤ P + ε := by
  by_cases hN : N = ⊤
  · rw [hN, EReal.coe_ennreal_top, EReal.sub_top] at h
    exact absurd h (not_lt_bot)
  · rw [sub_eq_real P N hP hN, EReal.coe_lt_coe_iff] at h
    rw [← ENNReal.toReal_le_toReal (by simp [hV, hN]) (by simp [hP]),
      ENNReal.toReal_add hV hN, ENNReal.toReal_add hP (by simp)]
    simp only [ENNReal.coe_toReal]
    linarith

theorem sub_le_imp (P N V : ℝ≥0∞) (hP : P ≠ ⊤) (h : (P : EReal) - (N : EReal) ≤ (V : EReal)) :
    P ≤ V + N := by
  by_cases hN : N = ⊤
  · rw [hN]; simp
  by_cases hV : V = ⊤
  · rw [hV]; simp
  rw [sub_eq_real P N hP hN, ← EReal.coe_ennreal_toReal hV, EReal.coe_le_coe_iff] at h
  rw [← ENNReal.toReal_le_toReal hP (by simp [hV, hN]), ENNReal.toReal_add hV hN]
  linarith

/-! ### Values of flows -/

section Values
variable {S : Type*} {A : S → Type*}

noncomputable def gpos (M : Model S A) : (t : S) → A t → ℝ≥0∞ :=
  fun t a => ENNReal.ofReal (M.reward t a)

noncomputable def gneg (M : Model S A) : (t : S) → A t → ℝ≥0∞ :=
  fun t a => ENNReal.ofReal (-M.reward t a)

theorem flow_le [∀ s, Nonempty (A s)] (M : Model S A) (hM : PositiveBounded M) (s : S)
    (μ : ℕ → PMF (Sigma A)) (hμ : Consistent M s μ) :
    flowAcc μ (gpos M) ≠ ⊤ ∧
    ((flowAcc μ (gpos M) : EReal) - (flowAcc μ (gneg M) : EReal)) ≤ optimalValue M s := by
  obtain ⟨π', hπ'⟩ := realize M s μ hμ
  have hfun : s225_sig M (markovPolicy π') s = μ := funext hπ'
  have hP : positiveReward M (markovPolicy π') s = flowAcc μ (gpos M) := by
    unfold positiveReward; rw [acc_eq_flow, hfun]; rfl
  have hN : negativeReward M (markovPolicy π') s = flowAcc μ (gneg M) := by
    unfold negativeReward; rw [acc_eq_flow, hfun]; rfl
  refine ⟨?_, ?_⟩
  · rw [← hP]; exact (hM.1 _ s).ne
  · rw [← hP, ← hN]
    exact le_iSup (fun π => policyValue M π s) (markovPolicy π')

theorem pv_eq (M : Model S A) (π : HRPolicy S A) (s : S) :
    policyValue M π s = ((flowAcc (s225_sig M π s) (gpos M) : EReal) -
      (flowAcc (s225_sig M π s) (gneg M) : EReal)) := by
  unfold policyValue positiveReward negativeReward
  rw [acc_eq_flow, acc_eq_flow]; rfl

/-- `v* ≥ 0`. -/
theorem opt_nonneg (M : Model S A) (hM : PositiveBounded M) (s : S) : 0 ≤ optimalValue M s := by
  choose a0 ha0 using hM.2
  let π : HRPolicy S A := fun h => PMF.pure (a0 h.2)
  have hN : negativeReward M π s = 0 := by
    unfold negativeReward accumulated
    apply ENNReal.tsum_eq_zero.mpr; intro n
    apply ENNReal.tsum_eq_zero.mpr; intro h
    apply ENNReal.tsum_eq_zero.mpr; intro a
    by_cases ha : a = a0 h.2
    · subst ha
      show _ * _ * ENNReal.ofReal (-M.reward h.2 (a0 h.2)) = 0
      rw [ENNReal.ofReal_of_nonpos (by linarith [ha0 h.2]), mul_zero]
    · show _ * (PMF.pure (a0 h.2)) a * _ = 0
      rw [PMF.pure_apply_of_ne _ _ ha, mul_zero, zero_mul]
  refine le_trans ?_ (le_iSup (fun π => policyValue M π s) π)
  unfold policyValue
  rw [hN, EReal.coe_ennreal_zero, sub_zero]
  exact EReal.coe_ennreal_nonneg _

/-- `v* < ∞`, by mixing policies with large rewards. -/
theorem opt_lt_top [∀ s, Nonempty (A s)] (M : Model S A) (hM : PositiveBounded M) (s : S) :
    optimalValue M s < ⊤ := by
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  have hk : ∀ k : ℕ, ∃ π : HRPolicy S A,
      ((2 ^ (k + 1) : ℝ) : EReal) < policyValue M π s := by
    intro k
    have : ((2 ^ (k + 1) : ℝ) : EReal) < optimalValue M s := by
      rw [hc]; exact EReal.coe_lt_top _
    exact lt_iSup_iff.mp this
  choose π hπ using hk
  have hW : HasSum (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1)) 1 := by
    rw [ENNReal.summable.hasSum_iff]
    simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let W : PMF ℕ := ⟨fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1), hW⟩
  let μ : ℕ → ℕ → PMF (Sigma A) := fun k => s225_sig M (π k) s
  have hcons := mix_consistent M s W μ (fun k => sig_consistent M (π k) s)
  have hfin := (flow_le M hM s _ hcons).1
  apply hfin
  rw [mix_acc]
  refine top_le_iff.mp ?_
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero (α := ℝ≥0∞))]
  apply ENNReal.tsum_le_tsum
  intro k
  have hPk : flowAcc (μ k) (gpos M) ≠ ⊤ := by
    have := (hM.1 (π k) s).ne
    unfold positiveReward at this; rwa [acc_eq_flow] at this
  have h1 := lt_sub_imp _ _ hPk _ (by rw [← pv_eq]; exact hπ k)
  have h2 : ENNReal.ofReal (2 ^ (k + 1) : ℝ) = (2 : ℝ≥0∞) ^ (k + 1) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [h2] at h1
  calc (1 : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 2 ^ (k + 1) := by
        rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
    _ ≤ W k * flowAcc (μ k) (gpos M) := mul_le_mul' le_rfl h1

/-- `𝓛 v* ≤ v*`, by concatenating a first action with near-optimal continuations. -/
theorem bellman_opt_le [Countable S] [∀ s, Nonempty (A s)] (M : Model S A)
    (hM : PositiveBounded M) :
    bellman M (optimalValue M) ≤ optimalValue M := by
  set V : S → ℝ≥0∞ := fun s => (optimalValue M s).toENNReal with hVdef
  have hVe : optimalValue M = fun t => (V t : EReal) :=
    coe_toENNReal_fun _ (fun s => opt_nonneg M hM s)
  have hVtop : ∀ s, V s ≠ ⊤ := fun s => EReal.toENNReal_ne_top_iff.mpr (opt_lt_top M hM s).ne
  intro s
  rw [hVe, bellman_le_coe]
  intro a
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- near-optimal policies from every successor
  have hk : ∀ t, ∃ π : HRPolicy S A,
      (((V t).toReal - ε : ℝ) : EReal) < policyValue M π t := by
    intro t
    have : (((V t).toReal - ε : ℝ) : EReal) < optimalValue M t := by
      rw [hVe]
      show _ < ((V t : ℝ≥0∞) : EReal)
      rw [← EReal.coe_ennreal_toReal (hVtop t), EReal.coe_lt_coe_iff]
      have : (0 : ℝ) < ε := hε
      linarith
    exact lt_iSup_iff.mp this
  choose π hπ using hk
  let ν : S → ℕ → PMF (Sigma A) := fun t => s225_sig M (π t) t
  set P : S → ℝ≥0∞ := fun t => flowAcc (ν t) (gpos M) with hPdef
  set N : S → ℝ≥0∞ := fun t => flowAcc (ν t) (gneg M) with hNdef
  have hPt : ∀ t, P t ≠ ⊤ := by
    intro t
    have := (hM.1 (π t) t).ne
    unfold positiveReward at this; rwa [acc_eq_flow] at this
  have hVN : ∀ t, V t + N t ≤ P t + ε := fun t =>
    choose_imp _ _ _ (hVtop t) (hPt t) ε (by rw [← pv_eq]; exact hπ t)
  have hcons := cat_consistent M s a ν (fun t => sig_consistent M (π t) t)
  obtain ⟨hfin, hle⟩ := flow_le M hM s _ hcons
  rw [cat_acc] at hfin
  change gpos M s a + ∑' t, M.transition s a t * P t ≠ ⊤ at hfin
  rw [cat_acc, cat_acc] at hle
  set p := M.transition s a
  have hsum : ∑' t, p t * V t + ∑' t, p t * N t ≤ ∑' t, p t * P t + ε := by
    rw [← ENNReal.tsum_add]
    calc ∑' t, (p t * V t + p t * N t) ≤ ∑' t, (p t * P t + p t * ε) := by
          apply ENNReal.tsum_le_tsum; intro t
          rw [← mul_add, ← mul_add]; exact mul_le_mul' le_rfl (hVN t)
      _ = ∑' t, p t * P t + ε := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle' : ((gpos M s a + ∑' t, p t * P t : ℝ≥0∞) : EReal) -
      ((gneg M s a + ∑' t, p t * N t : ℝ≥0∞) : EReal) ≤ ((V s : ℝ≥0∞) : EReal) := by
    rw [hVe] at hle; exact hle
  have hle2 := sub_le_imp _ _ _ hfin hle'
  have hNfin : ∑' t, p t * N t ≠ ⊤ := by
    intro hT
    have : ∑' t, p t * P t + (ε : ℝ≥0∞) = ⊤ := by
      apply top_le_iff.mp; rw [← hT]; exact le_trans le_add_self hsum
    rw [ENNReal.add_eq_top] at this
    rcases this with h | h
    · exact hfin (by rw [h]; simp)
    · exact ENNReal.coe_ne_top h
  apply ENNReal.le_of_add_le_add_right hNfin
  calc gpos M s a + ∑' t, p t * V t + ∑' t, p t * N t
      = gpos M s a + (∑' t, p t * V t + ∑' t, p t * N t) := by ring
    _ ≤ gpos M s a + (∑' t, p t * P t + ε) := add_le_add le_rfl hsum
    _ = (gpos M s a + ∑' t, p t * P t) + ε := by ring
    _ ≤ (V s + (gneg M s a + ∑' t, p t * N t)) + ε := add_le_add hle2 le_rfl
    _ = V s + gneg M s a + ε + ∑' t, p t * N t := by ring

end Values

end MSaux

theorem solution {S : Type*} {A : S → Type*}
    [Countable S] [Nonempty S] [∀ s, Countable (A s)] [∀ s, Nonempty (A s)]
    (M : Model S A) (hM : PositiveBounded M) :
    InVPlus (optimalValue M) ∧
    bellman M (optimalValue M) = optimalValue M ∧
    ∀ v : S → EReal, InVPlus v → bellman M v = v → optimalValue M ≤ v := by
  have hV : InVPlus (optimalValue M) := fun s =>
    ⟨MSaux.opt_nonneg M hM s, MSaux.opt_lt_top M hM s⟩
  have hsup : ∀ v : S → EReal, InVPlus v → bellman M v ≤ v → optimalValue M ≤ v :=
    fun v hv hb => supersolution_bound M hM v hv hb
  refine ⟨hV, MSaux.fix_of_sub M hM hV (MSaux.bellman_opt_le M hM) hsup, ?_⟩
  intro v hv hfix
  exact hsup v hv hfix.le
