-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:10:38.140427+00:00
-- url     : https://prove2.me/submissions/2b7f9ed8-7b5a-474a-907c-02007c91550f

import Theorems.hex_20.hex_a8.Thm_SwitchingRegret_Dyadic_lemma_4_3
import Theorems.hex_e1.hex_f8.Thm_SwitchingRegret_Dyadic_lemma_4_4
import Theorems.hex_b9.hex_33.Thm_SwitchingRegret_Dyadic_lemma_4_5
import Theorems.hex_66.hex_7f.Thm_SwitchingRegret_Dyadic_lemma_4_6
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_1d.hex_aa.Thm_SwitchingRegret_Dyadic_cont_measurable
import Theorems.hex_11.hex_f2.Thm_SwitchingRegret_Dyadic_trajectory_measurable
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts
import Theorems.hex_93.hex_b6.Thm_SwitchingRegret_Dyadic_pi_update_preserving
open MeasureTheory

namespace SwitchingRegret.Dyadic.L42
open SwitchingRegret.Dyadic

instance uniform01_prob : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01, Real.volume_Ioo]⟩

instance epochLaw_prob (T : ℕ) : IsProbabilityMeasure (epochLaw T) := by
  unfold epochLaw; infer_instance

theorem choose_congr {K T : ℕ} [NeZero K] (s : State K T) (t : ℕ) (xi xi' : EpochSeed T)
    (hrate : ∀ J, xi (.inr (.inr (.inr J))) = xi' (.inr (.inr (.inr J))))
    (h1 : xi (.inl (timeKey T t)) = xi' (.inl (timeKey T t)))
    (h2 : xi (.inr (.inl (timeKey T t))) = xi' (.inr (.inl (timeKey T t))))
    (h3 : xi (.inr (.inr (.inl (timeKey T t)))) = xi' (.inr (.inr (.inl (timeKey T t))))) :
    choose s t xi = choose s t xi' := by
  unfold choose launch mainRound mainSeed chalSeed intervalRate rateSeed
  rw [h1, h2, h3]; simp only [hrate]

theorem sa_congr {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi xi' : EpochSeed T)
    (hrate : ∀ J, xi (.inr (.inr (.inr J))) = xi' (.inr (.inr (.inr J)))) (n : ℕ)
    (hround : ∀ m, 1 ≤ m → m ≤ n →
      xi (.inl (timeKey T m)) = xi' (.inl (timeKey T m)) ∧
      xi (.inr (.inl (timeKey T m))) = xi' (.inr (.inl (timeKey T m))) ∧
      xi (.inr (.inr (.inl (timeKey T m)))) = xi' (.inr (.inr (.inl (timeKey T m))))) :
    stateAfter ell (fun _ => xi) false tau j n = stateAfter ell (fun _ => xi') false tau j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun m h1 h2 => hround m h1 (by omega))
    obtain ⟨a, b, c⟩ := hround (n + 1) (by omega) le_rfl
    simp only [stateAfter]
    rw [ih', choose_congr _ _ xi xi' hrate a b c]


theorem timeKey_ne {T m t : ℕ} (hm : m ≤ T) (ht : t ≤ T) (hne : m ≠ t) : timeKey T m ≠ timeKey T t := by
  intro h
  have := congrArg Fin.val h
  simp only [timeKey] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hne this

/-- Updating the round-`t` routing coordinate does not change decisions before round `t`
nor the state at round `t`. -/
theorem cont_update_route {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ T) (x : ℝ) :
    (∀ m, 1 ≤ m → m < t →
      cont ell j tau (Function.update xi (.inl (timeKey T t)) x) m = cont ell j tau xi m) ∧
    (cont ell j tau (Function.update xi (.inl (timeKey T t)) x) t).state =
      (cont ell j tau xi t).state := by
  set xi' := Function.update xi (.inl (timeKey T t)) x with hxi'
  have hrate : ∀ J, xi' (.inr (.inr (.inr J))) = xi (.inr (.inr (.inr J))) := fun J => by
    simp [hxi', Function.update_of_ne]
  have hround : ∀ m, 1 ≤ m → m < t →
      xi' (.inl (timeKey T m)) = xi (.inl (timeKey T m)) ∧
      xi' (.inr (.inl (timeKey T m))) = xi (.inr (.inl (timeKey T m))) ∧
      xi' (.inr (.inr (.inl (timeKey T m)))) = xi (.inr (.inr (.inl (timeKey T m)))) := by
    intro m h1 h2
    have hne : timeKey T m ≠ timeKey T t := timeKey_ne (by omega) htT (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> simp [hxi', Function.update_of_ne, hne]
  have hsa : ∀ n, n < t → stateAfter ell (fun _ => xi') false tau j n =
      stateAfter ell (fun _ => xi) false tau j n := fun n hn =>
    sa_congr ell j tau xi' xi hrate n (fun m h1 h2 => hround m h1 (by omega))
  refine ⟨fun m h1 h2 => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := hround m h1 h2
    show choose _ m _ = choose _ m _
    rw [hsa (m - 1) (by omega)]
    exact choose_congr _ _ _ _ hrate a b c
  · show (choose _ t _).state = (choose _ t _).state
    rw [hsa (t - 1) (by omega)]
    simp only [choose, launch, intervalRate, rateSeed, hrate]


theorem rho_mem {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (htau : tau ≤ T) : tau ≤ rho ell j tau xi ∧ rho ell j tau xi ≤ T := by
  simp only [rho]
  split_ifs with h
  · have := Finset.min'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    exact ⟨this.1.1, this.1.2⟩
  · exact ⟨htau, le_rfl⟩

theorem le_rho_iff {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (t : ℕ) (ht1 : 1 ≤ t) (htau : tau ≤ t) (ht : t ≤ T) :
    t ≤ rho ell j tau xi ↔ ∀ n ∈ Finset.Icc tau (t - 1),
      continuationCredit ell j tau xi n < 4 * (K : ℝ) * T * eta K T j := by
  simp only [rho]
  split_ifs with h
  · constructor
    · intro hle n hn
      by_contra hc
      push Not at hc
      simp only [Finset.mem_Icc] at hn
      refine absurd (lt_of_le_of_lt (Finset.min'_le _ n ?_) (by omega : n < t)) (not_lt.mpr hle)
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn.1, by omega⟩, hc⟩
    · intro hall
      by_contra hc
      push Not at hc
      have hm := Finset.min'_mem _ h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      have := hall (Finset.min' _ h) (by simp only [Finset.mem_Icc]; omega)
      linarith [hm.2]
  · simp only [ht, true_iff]
    intro n hn
    by_contra hc
    push Not at hc
    apply h
    refine ⟨n, ?_⟩
    simp only [Finset.mem_Icc, Finset.mem_filter] at hn ⊢
    exact ⟨⟨hn.1, by omega⟩, hc⟩


/-- the per-round main-sequence regret term -/
noncomputable def fr {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (t : ℕ)
    (xi : EpochSeed T) : ℝ :=
  dot (cont ell j tau xi t).state.q (ell t) - ell t (u t)

noncomputable def gr {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ) (t : ℕ)
    (xi : EpochSeed T) : ℝ :=
  if t ≤ rho ell j tau xi then fr ell u j tau t xi else 0

theorem gr_update {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ)
    (htau1 : 1 ≤ tau) (t : ℕ) (htau : tau ≤ t) (htT : t ≤ T) (xi : EpochSeed T) (x : ℝ) :
    gr ell u j tau t (Function.update xi (.inl (timeKey T t)) x) = gr ell u j tau t xi := by
  obtain ⟨hbefore, hstate⟩ := cont_update_route ell j tau xi t (by omega) htT x
  have hC : ∀ n, n ≤ t - 1 → continuationCredit ell j tau (Function.update xi (.inl (timeKey T t)) x) n
      = continuationCredit ell j tau xi n := by
    intro n hn
    unfold continuationCredit
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    rw [hbefore m (by omega) (by omega)]
  have hq : fr ell u j tau t (Function.update xi (.inl (timeKey T t)) x) = fr ell u j tau t xi := by
    unfold fr; rw [hstate]
  unfold gr
  rw [hq]
  congr 1
  apply propext
  rw [le_rho_iff ell j tau _ t (by omega) htau htT, le_rho_iff ell j tau _ t (by omega) htau htT]
  constructor
  · intro h n hn; rw [← hC n (Finset.mem_Icc.mp hn).2]; exact h n hn
  · intro h n hn; rw [hC n (Finset.mem_Icc.mp hn).2]; exact h n hn


theorem uniform01_half : (uniform01 {x : ℝ | ¬ x < 1 / 2}).toReal = 1 / 2 := by
  have hs : {x : ℝ | ¬ x < 1 / 2} = Set.Ici (1 / 2) := by ext x; simp
  rw [hs, uniform01, Measure.restrict_apply measurableSet_Ici]
  have : Set.Ici (1 / 2 : ℝ) ∩ Set.Ioo 0 1 = Set.Ico (1 / 2) 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_Ico]
    constructor
    · rintro ⟨a, _, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, c⟩; exact ⟨a, by linarith, c⟩
  rw [this, Real.volume_Ico]; norm_num

theorem route_half {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ)
    (htau1 : 1 ≤ tau) (t : ℕ) (htau : tau ≤ t) (htT : t ≤ T)
    (hg : Measurable (gr ell u j tau t (T := T))) (M : ℝ) (hgb : ∀ xi, |gr ell u j tau t (T := T) xi| ≤ M) :
    ∫ xi, (if (cont ell j tau xi t).main = false then gr ell u j tau t xi else 0) ∂epochLaw T
      = (1 / 2) * ∫ xi, gr ell u j tau t xi ∂epochLaw T := by
  set k : SeedKey T := .inl (timeKey T t) with hk
  have hF : (fun xi : EpochSeed T =>
      if (cont ell j tau xi t).main = false then gr ell u j tau t xi else 0) =
      fun xi => if xi k < 1 / 2 then 0 else gr ell u j tau t xi := by
    funext xi
    have : (cont ell j tau xi t).main = decide (xi k < 1 / 2) := rfl
    rw [this]
    by_cases h : xi k < 1 / 2
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  rw [hF]
  set F := fun xi : EpochSeed T => if xi k < 1 / 2 then 0 else gr ell u j tau t xi with hFdef
  have hFm : Measurable F :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply k) measurable_const) measurable_const hg
  have hFi : Integrable F (epochLaw T) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable M (Filter.Eventually.of_forall fun xi => ?_)
    simp only [hFdef, Real.norm_eq_abs]
    split_ifs
    · simp; exact le_trans (abs_nonneg _) (hgb xi)
    · exact hgb xi
  have hΦ := pi_update_preserving (fun _ : SeedKey T => uniform01) uniform01 k Prod.snd
    measurePreserving_snd
  have hE : epochLaw T = Measure.pi (fun _ : SeedKey T => uniform01) := rfl
  rw [hE] at hFi ⊢
  set Φ := fun p : EpochSeed T × ℝ => Function.update p.1 k (Prod.snd (p.1 k, p.2)) with hΦdef
  have key : ∫ xi, F xi ∂(Measure.pi fun _ : SeedKey T => uniform01) =
      ∫ p, F (Φ p) ∂((Measure.pi fun _ : SeedKey T => uniform01).prod uniform01) := by
    conv_lhs => rw [← hΦ.map_eq]
    exact integral_map hΦ.measurable.aemeasurable (hΦ.map_eq ▸ hFm.aestronglyMeasurable)
  rw [key, integral_prod (fun p => F (Φ p)) (hΦ.integrable_comp_of_integrable hFi)]
  have hin : ∀ xi : EpochSeed T, ∫ x, F (Φ (xi, x))
      ∂uniform01 = (1 / 2) * gr ell u j tau t xi := by
    intro xi
    have h1 : ∀ x, F (Φ (xi, x)) =
        Set.indicator {x : ℝ | ¬ x < 1 / 2} (fun _ => gr ell u j tau t xi) x := by
      intro x
      simp only [hFdef, hΦdef, Function.update_self, Set.indicator, Set.mem_ofPred_eq]
      rw [hk, gr_update ell u j tau htau1 t htau htT xi x]
      split_ifs <;> first | rfl | (exfalso; linarith)
    simp_rw [h1]
    have hms : MeasurableSet {x : ℝ | ¬ x < 1 / 2} :=
      (measurableSet_lt measurable_id measurable_const).compl
    rw [integral_indicator_const _ hms, measureReal_def, uniform01_half]; simp
  simp_rw [hin]
  rw [integral_const_mul]


theorem stoppedRegret_eq {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau : ℕ)
    (htT : tau ≤ T) (xi : EpochSeed T) :
    stoppedRegret ell u j tau xi = ∑ t ∈ Finset.Icc tau T, gr ell u j tau t xi := by
  have hr := (rho_mem ell j tau xi htT).2
  unfold stoppedRegret regretOn gr fr
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  · intro t _; simp

theorem mem_cover {K T : ℕ} (tau n : ℕ) (u : ℕ → Fin K) (J : Dyad T) (hJ : J ∈ cover T tau n u) :
    tau ≤ first J ∧ last J ≤ n ∧ constantOn u J := by
  classical
  unfold cover at hJ
  obtain ⟨hc, -⟩ := Finset.mem_filter.mp hJ
  obtain ⟨hf, hl, hco⟩ := Finset.mem_filter.mp hc
  unfold future at hf
  exact ⟨(Finset.mem_filter.mp hf).2, hl, hco⟩

theorem advantageSum_eq {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T) (S : ℕ) (hS : S < T)
    (ell : LossTable K) (u : ℕ → Fin K) (hu : switches T u ≤ S) (j tau : ℕ) (htau1 : 1 ≤ tau)
    (n : ℕ) (hn : tau ≤ n) (hnT : n ≤ T) (xi : EpochSeed T) :
    advantageSum ell u j tau xi n = ∑ t ∈ Finset.Icc tau n,
      (if (cont ell j tau xi t).main = false then fr ell u j tau t xi else 0) := by
  obtain ⟨hpart, -, -⟩ := lemma_4_3 hK hT S hS u hu tau n htau1 hn hnT
  set h : ℕ → ℝ := fun t => if (cont ell j tau xi t).main = false then fr ell u j tau t xi else 0
  have step1 : ∀ t ∈ Finset.Icc tau n,
      h t = ∑ J ∈ cover T tau n u, (if t ∈ rounds J then h t else 0) := by
    intro t ht
    obtain ⟨J0, ⟨hJ0, htJ0⟩, huniq⟩ := (hpart t).mpr ht
    rw [Finset.sum_eq_single J0]
    · simp [htJ0]
    · intro J hJ hne
      rw [if_neg]
      intro htJ; exact hne (huniq J ⟨hJ, htJ⟩)
    · intro h0; exact absurd hJ0 h0
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  unfold advantageSum
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨h1, h2, hconst⟩ := mem_cover tau n u J hJ
  have hsub : rounds J ⊆ Finset.Icc tau n := by
    intro t ht; simp only [rounds, Finset.mem_Icc] at ht ⊢; omega
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  unfold advantage
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htn : t ≤ n := by simp only [rounds, Finset.mem_Icc] at ht; omega
  simp only [h, fr, hconst t ht, htn, true_and]


theorem stoppedAdvantage_eq {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T) (S : ℕ) (hS : S < T)
    (ell : LossTable K) (u : ℕ → Fin K) (hu : switches T u ≤ S) (j tau : ℕ) (htau1 : 1 ≤ tau)
    (htT : tau ≤ T) (xi : EpochSeed T) :
    stoppedAdvantage ell u j tau xi = ∑ t ∈ Finset.Icc tau T,
      (if (cont ell j tau xi t).main = false then gr ell u j tau t xi else 0) := by
  obtain ⟨hr1, hr2⟩ := rho_mem ell j tau xi htT
  unfold stoppedAdvantage
  rw [advantageSum_eq hK hT S hS ell u hu j tau htau1 _ hr1 hr2 xi]
  unfold gr
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc tau T) (fun t => t ≤ rho ell j tau xi)]
  have h2 : ∑ t ∈ (Finset.Icc tau T).filter (fun t => ¬ t ≤ rho ell j tau xi),
      (if (cont ell j tau xi t).main = false then
        (if t ≤ rho ell j tau xi then fr ell u j tau t xi else 0) else 0) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    simp only [Finset.mem_filter] at ht
    simp [ht.2]
  rw [h2, add_zero]
  apply Finset.sum_congr
  · ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  · intro t ht
    simp only [Finset.mem_filter] at ht
    simp [ht.2]

theorem fr_abs_le {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (t : ℕ) (ht : t ∈ Finset.Icc tau T) (xi : EpochSeed T) :
    |fr ell u j tau t xi| ≤ 1 := by
  obtain ⟨-, -, ⟨hq0, hq1⟩, -⟩ := cont_invariants hK hT ell hell j tau hj htau xi t ht
  have ht1 : t ∈ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc] at ht htau ⊢; omega
  have hl := fun i => hell t ht1 i
  have hd0 : 0 ≤ dot (cont ell j tau xi t).state.q (ell t) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq0 i) (hl i).1
  have hd1 : dot (cont ell j tau xi t).state.q (ell t) ≤ 1 := by
    unfold dot
    calc ∑ i, (cont ell j tau xi t).state.q i * ell t i ≤ ∑ i, (cont ell j tau xi t).state.q i :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hq0 i) (hl i).2
      _ = 1 := hq1
  have := hl (u t)
  unfold fr
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

theorem gr_measurable {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) (j tau t : ℕ) :
    Measurable (gr ell u j tau t (T := T)) := by
  have hq : ∀ i, Measurable fun xi : EpochSeed T => (cont ell j tau xi t).state.q i := fun i =>
    (trajectory_measurable ell (fun θ _ => θ) (fun _ k => measurable_pi_apply k) false tau j t).2.1 i
  have hrho := (cont_measurable ell u j tau (T := T)).2.1
  have hfr : Measurable (fr ell u j tau t (T := T)) := by
    unfold fr dot
    exact (Finset.measurable_sum _ fun i _ => (hq i).mul_const _).sub_const _
  unfold gr
  exact Measurable.ite (hrho measurableSet_Ici) hfr measurable_const

theorem main_measurable {K T : ℕ} [NeZero K] (ell : LossTable K) (j tau t : ℕ) :
    Measurable fun xi : EpochSeed T => (cont ell j tau xi t).main :=
  (trajectory_measurable ell (fun θ _ => θ) (fun _ k => measurable_pi_apply k) false tau j t).2.2.2.2.2.2.1


theorem regret_two_adv {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) :
    Integrable (stoppedRegret ell u j tau) (epochLaw T) ∧
    Integrable (stoppedAdvantage ell u j tau) (epochLaw T) ∧
    Measurable (stoppedAdvantage ell u j tau (T := T)) ∧
    (∀ xi : EpochSeed T, |stoppedAdvantage ell u j tau xi| ≤ T) ∧
    (∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T) =
      2 * ∫ xi, stoppedAdvantage ell u j tau xi ∂epochLaw T := by
  have htau1 : 1 ≤ tau := (Finset.mem_Icc.mp htau).1
  have htT : tau ≤ T := (Finset.mem_Icc.mp htau).2
  have hgb : ∀ t ∈ Finset.Icc tau T, ∀ xi : EpochSeed T, |gr ell u j tau t xi| ≤ 1 := by
    intro t ht xi
    unfold gr; split_ifs
    · exact fr_abs_le hK hT ell hell u j tau hj htau t ht xi
    · simp
  set h : ℕ → EpochSeed T → ℝ := fun t xi =>
    if (cont ell j tau xi t).main = false then gr ell u j tau t xi else 0 with hdef
  have hhm : ∀ t, Measurable (h t) := fun t =>
    Measurable.ite ((main_measurable ell j tau t) (measurableSet_singleton false))
      (gr_measurable ell u j tau t) measurable_const
  have hhb : ∀ t ∈ Finset.Icc tau T, ∀ xi : EpochSeed T, |h t xi| ≤ 1 := by
    intro t ht xi; simp only [hdef]; split_ifs
    · exact hgb t ht xi
    · simp
  have hgi : ∀ t ∈ Finset.Icc tau T, Integrable (gr ell u j tau t) (epochLaw T) := fun t ht =>
    Integrable.of_bound (gr_measurable ell u j tau t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun xi => by rw [Real.norm_eq_abs]; exact hgb t ht xi)
  have hhi : ∀ t ∈ Finset.Icc tau T, Integrable (h t) (epochLaw T) := fun t ht =>
    Integrable.of_bound (hhm t).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun xi => by rw [Real.norm_eq_abs]; exact hhb t ht xi)
  have hreg : stoppedRegret ell u j tau = fun xi => ∑ t ∈ Finset.Icc tau T, gr ell u j tau t xi :=
    funext fun xi => stoppedRegret_eq ell u j tau htT xi
  have hadv : stoppedAdvantage ell u j tau = fun xi => ∑ t ∈ Finset.Icc tau T, h t xi :=
    funext fun xi => stoppedAdvantage_eq hK hT S hS ell u hu j tau htau1 htT xi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg]; exact integrable_finset_sum _ hgi
  · rw [hadv]; exact integrable_finset_sum _ hhi
  · rw [hadv]; exact Finset.measurable_sum _ fun t _ => hhm t
  · intro xi
    rw [hadv]
    calc |∑ t ∈ Finset.Icc tau T, h t xi| ≤ ∑ t ∈ Finset.Icc tau T, |h t xi| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc tau T, (1 : ℝ) := Finset.sum_le_sum fun t ht => hhb t ht xi
      _ = ((T + 1 - tau : ℕ) : ℝ) := by simp
      _ ≤ T := by exact_mod_cast (by omega : T + 1 - tau ≤ T)
  · rw [hreg, hadv, integral_finset_sum _ hgi, integral_finset_sum _ hhi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_Icc.mp ht
    rw [route_half ell u j tau htau1 t ht'.1 ht'.2 (gr_measurable ell u j tau t) 1 (hgb t ht)]
    ring

theorem alg_bound (L η KT S1 W Γ C adv : ℝ) (hL : 1 ≤ L) (hη : 0 < η) (hKT : 0 < KT)
    (hS1 : 0 < S1) (hE1 : 1 ≤ KT * η) (hdL : L ^ 2 ≤ KT * η ^ 2) (hΓ : 0 ≤ Γ)
    (h45 : (3 / 4 : ℝ) * W - KT * η / 2 - 4 * Γ ≤ C) (hC : C ≤ 4 * (KT * η) + 1)
    (h44 : adv ≤ (W + 4 * L / η * L / 2) / (1 / L ^ 2) +
      Real.sqrt (2 * S1 * L * (4 * L / η) * (W + 4 * L / η * L / 2)) / (1 / L ^ 2)) :
    adv ≤ L ^ 2 * (10 * (KT * η) + 6 * Γ) +
      3 / 2 * L ^ 3 * Real.sqrt (S1 * KT) * (11 + 6 * Γ / (KT * η)) := by
  set E := KT * η with hE
  have hEpos : 0 < E := by linarith
  have hd : 4 * L / η * L / 2 ≤ 2 * E := by
    rw [div_mul_eq_mul_div, div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hX : W + 4 * L / η * L / 2 ≤ 10 * E + 6 * Γ := by nlinarith
  set X' := 10 * E + 6 * Γ with hX'
  have hX'0 : 0 ≤ X' := by positivity
  have hLp : 0 < L := by linarith
  have h1 : (W + 4 * L / η * L / 2) / (1 / L ^ 2) ≤ L ^ 2 * X' := by
    rw [div_div_eq_mul_div, div_one]
    nlinarith [sq_nonneg L]
  have h2 : Real.sqrt (2 * S1 * L * (4 * L / η) * (W + 4 * L / η * L / 2)) / (1 / L ^ 2) ≤
      3 / 2 * L ^ 3 * Real.sqrt (S1 * KT) * (11 + 6 * Γ / E) := by
    rw [div_div_eq_mul_div, div_one]
    have hmono : Real.sqrt (2 * S1 * L * (4 * L / η) * (W + 4 * L / η * L / 2)) ≤
        Real.sqrt (2 * S1 * L * (4 * L / η) * X') := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left hX
      positivity
    have hkey : Real.sqrt (2 * S1 * L * (4 * L / η) * X') ≤
        L * (3 / 2 * Real.sqrt (S1 * KT) * (1 + X' / E)) := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · have hsq : Real.sqrt (S1 * KT) ^ 2 = S1 * KT := Real.sq_sqrt (by positivity)
        have hz : 0 ≤ X' / E := by positivity
        have e1 : 2 * S1 * L * (4 * L / η) * X' = 8 * L ^ 2 * (S1 * KT) * (X' / E) := by
          rw [hE]; field_simp; ring
        rw [e1, mul_pow, mul_pow, mul_pow, hsq]
        have : 4 * (X' / E) ≤ (1 + X' / E) ^ 2 := by nlinarith [sq_nonneg (1 - X' / E)]
        have hA : 0 ≤ L ^ 2 * (S1 * KT) := by positivity
        nlinarith
    have e2 : 1 + X' / E = 11 + 6 * Γ / E := by
      rw [hX']; field_simp; ring
    calc Real.sqrt (2 * S1 * L * (4 * L / η) * (W + 4 * L / η * L / 2)) * L ^ 2
        ≤ L * (3 / 2 * Real.sqrt (S1 * KT) * (1 + X' / E)) * L ^ 2 :=
          mul_le_mul_of_nonneg_right (hmono.trans hkey) (by positivity)
      _ = 3 / 2 * L ^ 3 * Real.sqrt (S1 * KT) * (11 + 6 * Γ / E) := by rw [e2]; ring
  linarith

theorem credit_rho_le {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) (xi : EpochSeed T) :
    continuationCredit ell j tau xi (rho ell j tau xi) ≤ 4 * (K : ℝ) * T * eta K T j + 1 := by
  have htau1 : 1 ≤ tau := (Finset.mem_Icc.mp htau).1
  have htT : tau ≤ T := (Finset.mem_Icc.mp htau).2
  obtain ⟨hr1, hr2⟩ := rho_mem ell j tau xi htT
  set m := rho ell j tau xi with hm
  have hthr : 0 < 4 * (K : ℝ) * T * eta K T j := by
    have := (constants_facts hK hT).2.2.2.2.2.1 j
    have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    positivity
  have hprev : continuationCredit ell j tau xi (m - 1) < 4 * (K : ℝ) * T * eta K T j := by
    by_cases hlt : tau ≤ m - 1
    · exact (le_rho_iff ell j tau xi m (by omega) hr1 hr2).mp le_rfl (m - 1)
        (Finset.mem_Icc.mpr ⟨hlt, le_rfl⟩)
    · have : Finset.Icc tau (m - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      unfold continuationCredit; rw [this, Finset.sum_empty]; exact hthr
  have hZ : |creditSample (cont ell j tau xi m) (ell m (cont ell j tau xi m).arm)| ≤ 1 :=
    (cont_invariants hK hT ell hell j tau hj htau xi m (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsplit : continuationCredit ell j tau xi m = continuationCredit ell j tau xi (m - 1) +
      creditSample (cont ell j tau xi m) (ell m (cont ell j tau xi m).arm) := by
    unfold continuationCredit
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    rw [Finset.sum_Icc_succ_top (by omega), ← hm1]
  rw [hsplit]
  linarith [(abs_le.mp hZ).2]

theorem ae_seed_pos (T : ℕ) : ∀ᵐ xi ∂epochLaw T, ∀ k, 0 < xi k := by
  rw [ae_all_iff]
  intro k
  have hmp := measurePreserving_eval (fun _ : SeedKey T => uniform01) k
  rw [ae_iff]
  have hs : {xi : EpochSeed T | ¬ 0 < xi k} = (Function.eval k) ⁻¹' (Set.Iic 0) := by
    ext xi; simp
  rw [hs, show epochLaw T = Measure.pi fun _ : SeedKey T => uniform01 from rfl,
    hmp.measure_preimage measurableSet_Iic.nullMeasurableSet, uniform01,
    Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic (0 : ℝ) ∩ Set.Ioo 0 1 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2; linarith
  rw [this, measure_empty]

theorem Gamma_nonneg {K T : ℕ} (hK : 2 ≤ K) (hT : K < T) (j tau : ℕ) (xi : EpochSeed T)
    (hxi : ∀ k, 0 < xi k) : 0 ≤ Gamma K T j tau xi := by
  have hα : 0 < alpha T := by
    have := (constants_facts hK hT).2.2.2.1
    unfold alpha
    have : (0 : ℝ) < L T := by exact_mod_cast (show 0 < L T by omega)
    positivity
  have hη := (constants_facts hK hT).2.2.2.2.2.1 j
  unfold Gamma
  refine Finset.sum_nonneg fun J _ => mul_nonneg (by positivity) (le_min ?_ hα.le)
  unfold intervalRate rateSeed
  have := hxi (.inr (.inr (.inr J)))
  positivity


theorem Tdelta_le (T : ℕ) (hT3 : (3 : ℝ) ≤ T) : (T : ℝ) * (T * (2 * delta0 T)) ≤ 1 := by
  unfold delta0
  have hT0 : (0 : ℝ) < T := by linarith
  rw [zpow_neg, zpow_ofNat]
  have : (T : ℝ) * (T * (2 * ((T : ℝ) ^ 3)⁻¹)) = 2 / T := by field_simp
  rw [this, div_le_one hT0]; linarith

theorem adv_bound {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T) :
    (∫ xi, stoppedAdvantage ell u j tau xi ∂epochLaw T) ≤
      18 * (eta K T j * K * T * (L T : ℝ) ^ 2 +
        Real.sqrt (((S + 1 : ℕ) : ℝ) * K * T) * (L T : ℝ) ^ 3) := by
  have htau1 : 1 ≤ tau := (Finset.mem_Icc.mp htau).1
  have htT : tau ≤ T := (Finset.mem_Icc.mp htau).2
  obtain ⟨-, hadvI, -, hadvB, -⟩ := regret_two_adv hK hT ell hell S hS u hu j tau hj htau
  obtain ⟨hΓI, hΓE⟩ := lemma_4_6 hK hT j tau hj htau
  obtain ⟨hlog, h8, -, h9, -, hetapos, hetamono, -, hKTeta1, -⟩ := constants_facts hK hT
  have hcm := cont_measurable ell u j tau (T := T)
  have hCm : ∀ n, Measurable fun xi : EpochSeed T => continuationCredit ell j tau xi n := hcm.1
  have hWm : ∀ n, Measurable fun xi : EpochSeed T => W ell u j tau xi n := hcm.2.2.2.2.2.1
  have hGm : Measurable fun xi : EpochSeed T => Gamma K T j tau xi := hcm.2.2.2.2.2.2.1
  have hAm : ∀ n, Measurable fun xi : EpochSeed T => advantageSum ell u j tau xi n :=
    hcm.2.2.2.2.2.2.2.2.1
  -- constants
  set Lr : ℝ := (L T : ℝ) with hLr
  set η := eta K T j with hηdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast (show 3 ≤ T by omega)
  set KT : ℝ := (K : ℝ) * T with hKT
  have hKTpos : 0 < KT := by positivity
  have hL1 : 1 ≤ Lr := by rw [hLr]; exact_mod_cast (show 1 ≤ L T by omega)
  have hL9 : 9 ≤ Lr := by rw [hLr]; exact_mod_cast h9
  have hη : 0 < η := hetapos j
  have hη1 : eta K T 1 ≤ η := hetamono j (Finset.mem_Icc.mp hj).1
  have hη1pos : 0 < eta K T 1 := hetapos 1
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hKT1 : (1 : ℝ) ≤ KT := by rw [hKT]; nlinarith
  have hsqKT : 1 ≤ Real.sqrt KT := Real.one_le_sqrt.mpr hKT1
  have hE1' : 9 ≤ KT * η := by
    have : KT * eta K T 1 = Lr * Real.sqrt KT := hKTeta1
    nlinarith
  have hE1 : 1 ≤ KT * η := by linarith
  have hdL : Lr ^ 2 ≤ KT * η ^ 2 := by
    have h1 : KT * eta K T 1 = Lr * Real.sqrt KT := hKTeta1
    have hs : Real.sqrt KT ^ 2 = KT := Real.sq_sqrt hKTpos.le
    have h2 : (KT * eta K T 1) ^ 2 = Lr ^ 2 * KT := by rw [h1, mul_pow, hs]
    have h2' : KT * (KT * eta K T 1 ^ 2) = KT * Lr ^ 2 := by
      rw [show KT * (KT * eta K T 1 ^ 2) = (KT * eta K T 1) ^ 2 by ring, h2]; ring
    have h3 : KT * eta K T 1 ^ 2 = Lr ^ 2 := by
      have := mul_left_cancel₀ hKTpos.ne' h2'; linarith
    nlinarith [mul_le_mul hη1 hη1 hη1pos.le hη.le]
  set S1 : ℝ := ((S + 1 : ℕ) : ℝ) with hS1
  have hS1pos : 0 < S1 := by positivity
  set sA := Real.sqrt (S1 * KT) with hsA
  set E := KT * η with hE
  set c0 : ℝ := Lr ^ 2 * (10 * E) + 3 / 2 * Lr ^ 3 * sA * 11 with hc0
  set c1 : ℝ := 6 * Lr ^ 2 + 3 / 2 * Lr ^ 3 * sA * 6 / E with hc1
  have hc0n : 0 ≤ c0 := by positivity
  have hc1n : 0 ≤ c1 := by positivity
  -- bad event
  set Bad : Set (EpochSeed T) := ⋃ n ∈ Finset.Icc tau T,
    ({xi | (W ell u j tau xi n + d K T j * L T / 2) / alpha T +
      Real.sqrt (2 * (S + 1 : ℕ) * L T * d K T j *
        (W ell u j tau xi n + d K T j * L T / 2)) / alpha T < advantageSum ell u j tau xi n} ∪
     {xi | (3 / 4 : ℝ) * W ell u j tau xi n - (K : ℝ) * T * eta K T j / 2 -
      4 * Gamma K T j tau xi > continuationCredit ell j tau xi n}) with hBad
  have hBadm : MeasurableSet Bad := by
    refine Finset.measurableSet_biUnion _ fun n _ => MeasurableSet.union ?_ ?_
    · refine measurableSet_lt ?_ (hAm n)
      exact (((hWm n).add_const _).div_const _).add
        ((((hWm n).add_const _).const_mul _).sqrt.div_const _)
    · refine measurableSet_lt (hCm n) ?_
      exact (((hWm n).const_mul _).sub_const _).sub (hGm.const_mul _)
  have hδ0 : 0 ≤ delta0 T := by unfold delta0; positivity
  have hBadle : (epochLaw T Bad).toReal ≤ T * (2 * delta0 T) := by
    have h1 : epochLaw T Bad ≤ ENNReal.ofReal (∑ _n ∈ Finset.Icc tau T, 2 * delta0 T) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      refine (measure_union_le _ _).trans ?_
      rw [show 2 * delta0 T = delta0 T + delta0 T by ring, ENNReal.ofReal_add hδ0 hδ0]
      exact add_le_add (lemma_4_4 hK hT ell hell S hS u hu j tau hj htau n hn)
        (lemma_4_5 hK hT ell hell S hS u hu j tau hj htau n hn)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (by omega : T + 1 - tau ≤ T)
  -- pointwise bound
  have hpt : ∀ᵐ xi ∂epochLaw T, stoppedAdvantage ell u j tau xi ≤
      c0 + c1 * Gamma K T j tau xi + Bad.indicator (fun _ => (T : ℝ)) xi := by
    filter_upwards [ae_seed_pos T] with xi hxi
    have hΓ := Gamma_nonneg hK hT j tau xi hxi
    by_cases hb : xi ∈ Bad
    · rw [Set.indicator_of_mem hb]
      have := le_trans (le_abs_self _) (hadvB xi)
      nlinarith
    · rw [Set.indicator_of_notMem hb, add_zero]
      obtain ⟨hr1, hr2⟩ := rho_mem ell j tau xi htT
      have hn : rho ell j tau xi ∈ Finset.Icc tau T := Finset.mem_Icc.mpr ⟨hr1, hr2⟩
      have hnot : ¬ (xi ∈ _ ∪ _) := fun h => hb (Set.mem_biUnion hn h)
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt, gt_iff_lt] at hnot
      obtain ⟨h44, h45⟩ := hnot
      have hC := credit_rho_le hK hT ell hell j tau hj htau xi
      unfold d alpha at h44
      have key := alg_bound Lr η KT S1 (W ell u j tau xi (rho ell j tau xi)) (Gamma K T j tau xi)
        (continuationCredit ell j tau xi (rho ell j tau xi)) (stoppedAdvantage ell u j tau xi)
        hL1 hη hKTpos hS1pos hE1 hdL hΓ (by rw [hKT]; linarith) (by rw [hKT]; linarith) h44
      refine key.trans (le_of_eq ?_)
      simp only [hc0, hc1, hsA, hE]
      ring
  -- integrate
  have hBI : Integrable (Bad.indicator fun _ => (T : ℝ)) (epochLaw T) :=
    (integrable_const _).indicator hBadm
  have hRI : Integrable (fun xi => c0 + c1 * Gamma K T j tau xi +
      Bad.indicator (fun _ => (T : ℝ)) xi) (epochLaw T) :=
    ((integrable_const _).add (hΓI.const_mul _)).add hBI
  have hint := integral_mono_ae hadvI hRI hpt
  rw [integral_add (f := fun x => c0 + c1 * Gamma K T j tau x)
      (g := Bad.indicator fun _ => (T : ℝ)) ((integrable_const _).add (hΓI.const_mul _)) hBI,
    integral_add (f := fun _ => c0) (g := fun x => c1 * Gamma K T j tau x)
      (integrable_const _) (hΓI.const_mul _), integral_const, integral_const_mul,
    integral_indicator_const _ hBadm] at hint
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, smul_eq_mul] at hint
  -- arithmetic
  have hTδ : (T : ℝ) * (T * (2 * delta0 T)) ≤ 1 := Tdelta_le T hT3
  have hbad' : (epochLaw T Bad).toReal * T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hBadle hT0.le
    linarith
  have hΓE' : ∫ xi, Gamma K T j tau xi ∂epochLaw T ≤ E / 16 := by
    rw [hE, hKT]; linarith [hΓE]
  have hc1E : c1 * (∫ xi, Gamma K T j tau xi ∂epochLaw T) ≤ c1 * (E / 16) :=
    mul_le_mul_of_nonneg_left hΓE' hc1n
  have hc1val : c1 * (E / 16) = 6 / 16 * Lr ^ 2 * E + 9 / 16 * Lr ^ 3 * sA := by
    rw [hc1]; field_simp; ring
  have hLE : 1 ≤ Lr ^ 2 * E := by
    have : 1 ≤ Lr ^ 2 := one_le_pow₀ hL1
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Lr ^ 2 * E := mul_le_mul this hE1 (by norm_num) (by positivity)
  have hsAeq : Real.sqrt (((S + 1 : ℕ) : ℝ) * K * T) = sA := by
    rw [hsA, hS1, hKT, mul_assoc]
  rw [hsAeq]
  have hfin : η * K * T * Lr ^ 2 = Lr ^ 2 * E := by rw [hE, hKT]; ring
  rw [hfin]
  have hsA0 : 0 ≤ sA := Real.sqrt_nonneg _
  have hc0' : c0 = 10 * (Lr ^ 2 * E) + 33 / 2 * (sA * Lr ^ 3) := by rw [hc0]; ring
  have hc1' : c1 * (E / 16) = 6 / 16 * (Lr ^ 2 * E) + 9 / 16 * (sA * Lr ^ 3) := by
    rw [hc1val]; ring
  have hpos3 : 0 ≤ sA * Lr ^ 3 := by positivity
  linarith

end SwitchingRegret.Dyadic.L42

open SwitchingRegret.Dyadic

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (K T : ℕ) [NeZero K], 2 ≤ K → K < T →
      ∀ (ell : LossTable K), validLoss T ell →
      ∀ (S : ℕ), S < T → ∀ (u : ℕ → Fin K), switches T u ≤ S →
      ∀ (j tau : ℕ), j ∈ Finset.Icc 1 T → tau ∈ Finset.Icc 1 T →
      let B := C * (eta K T j * K * T * (L T : ℝ) ^ 2 +
        Real.sqrt (((S + 1 : ℕ) : ℝ) * K * T) * (L T : ℝ) ^ 3)
      Integrable (stoppedAdvantage ell u j tau) (epochLaw T) ∧
      Integrable (stoppedRegret ell u j tau) (epochLaw T) ∧
        (∫ xi, stoppedAdvantage ell u j tau xi ∂epochLaw T) ≤ B ∧
        (∫ xi, stoppedRegret ell u j tau xi ∂epochLaw T) ≤ B := by
  refine ⟨36, by norm_num, ?_⟩
  intro K T _ hK hT ell hell S hS u hu j tau hj htau
  obtain ⟨hregI, hadvI, -, -, heq⟩ :=
    SwitchingRegret.Dyadic.L42.regret_two_adv hK hT ell hell S hS u hu j tau hj htau
  have hb := SwitchingRegret.Dyadic.L42.adv_bound hK hT ell hell S hS u hu j tau hj htau
  have hη := (constants_facts hK hT).2.2.2.2.2.1 j
  have hnn : 0 ≤ eta K T j * K * T * (L T : ℝ) ^ 2 +
      Real.sqrt (((S + 1 : ℕ) : ℝ) * K * T) * (L T : ℝ) ^ 3 := by positivity
  refine ⟨hadvI, hregI, ?_, ?_⟩
  · linarith
  · rw [heq]; linarith
