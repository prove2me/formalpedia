-- Prove2me | solution 1 for ProperEqExtensive.PPE.pure_proper_of_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:44:49.382196+00:00
-- url     : https://prove2.me/submissions/3d583a5d-5626-43c0-a202-10afc352370e

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology Polynomial

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical


theorem poly_sign_eventually (q : ℝ[X]) :
    (∀ᶠ ε in 𝓝[>] (0:ℝ), 0 ≤ q.eval ε) ∨ (∀ᶠ ε in 𝓝[>] (0:ℝ), q.eval ε < 0) := by
  by_cases hq : q = 0
  · left; subst hq; simp
  set R := q.roots.toFinset.filter (fun r => 0 < r)
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 < u ∧ ∀ r ∈ R, u ≤ r := by
    by_cases hR : R.Nonempty
    · exact ⟨R.min' hR, (Finset.mem_filter.1 (R.min'_mem hR)).2, fun r hr => R.min'_le r hr⟩
    · exact ⟨1, one_pos, fun r hr => absurd ⟨r, hr⟩ hR⟩
  have hnz : ∀ x ∈ Set.Ioo 0 u, q.eval x ≠ 0 := by
    intro x hx h0
    have : x ∈ R := Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq).2 h0), hx.1⟩
    linarith [hu x this, hx.2]
  have hmem : Set.Ioo (0:ℝ) u ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hu0
  by_cases hs : 0 ≤ q.eval (u / 2)
  · left
    filter_upwards [hmem] with t ht
    by_contra hneg; push Not at hneg
    have hcont : ContinuousOn (fun x => q.eval x) (Set.uIcc t (u/2)) := q.continuous.continuousOn
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont (show (0:ℝ) ∈ Set.uIcc (q.eval t) (q.eval (u/2)) from
      Set.mem_uIcc.2 (Or.inl ⟨hneg.le, hs⟩))
    have : c ∈ Set.Ioo 0 u := by
      rcases Set.mem_uIcc.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
    exact hnz c this hc0
  · right; push Not at hs
    filter_upwards [hmem] with t ht
    by_contra hpos; push Not at hpos
    have hcont : ContinuousOn (fun x => q.eval x) (Set.uIcc t (u/2)) := q.continuous.continuousOn
    obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont (show (0:ℝ) ∈ Set.uIcc (q.eval t) (q.eval (u/2)) from
      Set.mem_uIcc.2 (Or.inr ⟨hs.le, hpos⟩))
    have : c ∈ Set.Ioo 0 u := by
      rcases Set.mem_uIcc.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ht.1, ht.2]
    exact hnz c this hc0


theorem exists_top {α : Type} [Finite α] [Nonempty α] (R : α → α → Prop) (hrefl : ∀ a, R a a)
    (htot : ∀ a b, R a b ∨ R b a) (htr : ∀ a b c, R a b → R b c → R a c) : ∃ t, ∀ a, R a t := by
  haveI := Fintype.ofFinite α
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ (fun a => (Finset.univ.filter (fun b => R b a)).card)
    Finset.univ_nonempty
  refine ⟨t, fun a => ?_⟩
  by_contra hna
  have hta : R t a := (htot a t).resolve_left hna
  have hsub : Finset.univ.filter (fun b => R b t) ⊂ Finset.univ.filter (fun b => R b a) := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun b hb => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact htr _ _ _ hb hta
    · have : a ∈ Finset.univ.filter (fun b => R b a) := by simp [hrefl a]
      rw [← heq] at this; simp at this; exact hna this
  have := ht a (Finset.mem_univ a)
  exact absurd (Finset.card_lt_card hsub) (not_lt.2 this)

end ProperEqExtensive.PPE


open Filter Topology Polynomial

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

theorem expUtil_eq_sum_dev (G : NFGame ι S) (i : ι) (π : ∀ j, S j → ℝ) :
    G.expUtil i π = ∑ a, π i a * G.devUtil i a π := by
  unfold NFGame.devUtil NFGame.expUtil
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s i)]
  · rw [← mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, pureMixed, if_true]
    rw [one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · intro b _ hb
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [pureMixed, Ne.symm hb]
  · simp

theorem dev_update (G : NFGame ι S) (i : ι) (b : S i) (x : ∀ j, S j → ℝ) (y : S i → ℝ) :
    G.devUtil i b (Function.update x i y) = G.devUtil i b x := by
  unfold NFGame.devUtil; rw [Function.update_idem]


noncomputable def tau (i : ι) (b b' : S i) : Equiv.Perm (∀ j, S j) :=
  Function.Involutive.toPerm (fun s => Function.update s i (Equiv.swap b b' (s i))) (by
    intro s; simp)

theorem tau_apply (i : ι) (b b' : S i) (s : ∀ j, S j) :
    tau i b b' s = Function.update s i (Equiv.swap b b' (s i)) := rfl

theorem dev_diff_const (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (i : ι) (x : ∀ j, S j → ℝ) (b b' : S i) :
    (⟨fun _ => Φ⟩ : NFGame ι S).devUtil i b x - G.devUtil i b x =
      (⟨fun _ => Φ⟩ : NFGame ι S).devUtil i b' x - G.devUtil i b' x := by
  unfold NFGame.devUtil NFGame.expUtil
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  set g : (∀ j, S j) → ℝ := fun s => Φ s - G.u i s
  have hg : ∀ s a, g (Function.update s i a) = g s := by
    intro s a; simp only [g]; linarith [hpot i s a]
  set P : S i → (∀ j, S j) → ℝ := fun c s => ∏ j, Function.update x i (pureMixed c) j (s j)
  change ∑ s, P b s * g s = ∑ s, P b' s * g s
  rw [← Equiv.sum_comp (tau i b b') (fun s => P b' s * g s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  · simp only [P, tau_apply]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, pureMixed]
      congr 1
      apply propext
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj]
  · rw [tau_apply]; exact (hg s _).symm


theorem pot_transfer (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (i : ι) (x : ∀ j, S j → ℝ) (y : S i → ℝ) (hx : ∑ b, x i b = 1) (hy : ∑ b, y b = 1) :
    (⟨fun _ => Φ⟩ : NFGame ι S).expUtil i (Function.update x i y) - (⟨fun _ => Φ⟩ : NFGame ι S).expUtil i x =
      G.expUtil i (Function.update x i y) - G.expUtil i x := by
  set GΦ : NFGame ι S := ⟨fun _ => Φ⟩
  rw [expUtil_eq_sum_dev GΦ, expUtil_eq_sum_dev GΦ, expUtil_eq_sum_dev G, expUtil_eq_sum_dev G]
  simp only [Function.update_self, dev_update]
  obtain ⟨b0⟩ : Nonempty (S i) := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hx
  set c := GΦ.devUtil i b0 x - G.devUtil i b0 x
  have hc : ∀ b, GΦ.devUtil i b x = G.devUtil i b x + c := by
    intro b; have := dev_diff_const G Φ hpot i x b b0; simp only [c]; linarith
  simp only [hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx, hy]
  ring

end ProperEqExtensive.PPE


open Filter Topology Polynomial

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]


noncomputable def zf (n : ℕ) (ε : ℝ) : ℝ := ∑ k : Fin n, ε ^ (k : ℕ)


noncomputable def strat (π : ∀ i, S i ≃ Fin (Fintype.card (S i))) (ε : ℝ) : ∀ i, S i → ℝ :=
  fun i a => ε ^ (π i a : ℕ) / zf (Fintype.card (S i)) ε

theorem sum_pow_ord (n : ℕ) {α : Type} [Fintype α] (e : α ≃ Fin n) (ε : ℝ) :
    ∑ a, ε ^ (e a : ℕ) = zf n ε := by
  unfold zf; exact Equiv.sum_comp e (fun k : Fin n => ε ^ (k : ℕ))

theorem zf_pos (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) : 0 < zf n ε := by
  unfold zf
  exact Finset.sum_pos (fun k _ => pow_pos hε _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩


noncomputable def Qp (Φ : (∀ i, S i) → ℝ) (π : ∀ i, S i ≃ Fin (Fintype.card (S i))) : ℝ[X] :=
  ∑ s : (∀ i, S i), C (Φ s) * X ^ (∑ j, (π j (s j) : ℕ))

theorem W_eq (Φ : (∀ i, S i) → ℝ) (π : ∀ i, S i ≃ Fin (Fintype.card (S i))) (ε : ℝ) :
    ∑ s : (∀ i, S i), (∏ j, strat π ε j (s j)) * Φ s =
      (∏ j, zf (Fintype.card (S j)) ε)⁻¹ * (Qp Φ π).eval ε := by
  unfold Qp strat
  rw [eval_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [div_eq_inv_mul]; ring

end ProperEqExtensive.PPE


open Filter Topology Polynomial

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

abbrev Ords (S : ι → Type) [∀ i, Fintype (S i)] := ∀ i, S i ≃ Fin (Fintype.card (S i))


theorem strat_swap (π : Ords S) (i : ι) (a a' : S i) (ε : ℝ) :
    strat (Function.update π i ((Equiv.swap a a').trans (π i))) ε =
      Function.update (strat π ε) i (fun b => strat π ε i (Equiv.swap a a' b)) := by
  funext j b
  by_cases hj : j = i
  · subst hj; simp [strat]
  · simp [strat, Function.update_of_ne hj]

theorem strat_sum (π : Ords S) (ε : ℝ) (hε : 0 < ε) (i : ι) (hn : 0 < Fintype.card (S i)) :
    ∑ b, strat π ε i b = 1 := by
  unfold strat
  rw [← Finset.sum_div, sum_pow_ord, div_self (zf_pos _ hn ε hε).ne']


theorem eps_proper_of_max (G : NFGame ι S) [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (πs : Ords S) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmax : ∀ π : Ords S, (Qp Φ π).eval ε ≤ (Qp Φ πs).eval ε) :
    G.IsEpsProperEq ε (strat πs ε) := by
  intro i
  have hn : ∀ j, 0 < Fintype.card (S j) := fun j => Fintype.card_pos
  refine ⟨⟨fun a => div_pos (pow_pos hε0 _) (zf_pos _ (hn i) ε hε0), strat_sum πs ε hε0 i (hn i)⟩,
    fun a a' hlt => ?_⟩
  set x := strat πs ε
  have hz := zf_pos _ (hn i) ε hε0
  by_cases hr : (πs i a' : ℕ) < (πs i a : ℕ)
  · show ε ^ (πs i a : ℕ) / _ ≤ ε * (ε ^ (πs i a' : ℕ) / _)
    rw [← mul_div_assoc, ← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hε0.le hε1.le hr) hz.le
  · exfalso
    have hne : a ≠ a' := by rintro rfl; exact lt_irrefl _ hlt
    have hlt' : (πs i a : ℕ) < (πs i a' : ℕ) := by
      rcases lt_or_eq_of_le (not_lt.1 hr) with h | h
      · exact h
      · exact absurd ((πs i).injective (Fin.ext h)) hne
    set π' : Ords S := Function.update πs i ((Equiv.swap a a').trans (πs i))
    set y : S i → ℝ := fun b => x i (Equiv.swap a a' b)
    have hx1 : ∑ b, x i b = 1 := strat_sum πs ε hε0 i (hn i)
    have hy1 : ∑ b, y b = 1 := by
      simp only [y]; rw [Equiv.sum_comp (Equiv.swap a a') (fun b => x i b)]; exact hx1
    have hxa : x i a' < x i a := by
      simp only [x, strat]
      exact div_lt_div_of_pos_right (pow_lt_pow_right_of_lt_one₀ hε0 hε1 hlt') hz
    
    have hgain : 0 < G.expUtil i (Function.update x i y) - G.expUtil i x := by
      rw [PPE.expUtil_eq_sum_dev G i (Function.update x i y), PPE.expUtil_eq_sum_dev G i x]
      simp only [Function.update_self, PPE.dev_update]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      rw [Finset.sum_eq_add a a' hne]
      · simp only [y, Equiv.swap_apply_left, Equiv.swap_apply_right]
        nlinarith
      · intro c _ hc
        simp [y, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2]
      · simp
      · simp
    have hW := PPE.pot_transfer G Φ hpot i x y hx1 hy1
    
    have hle := hmax π'
    have hpos : 0 < (∏ j, zf (Fintype.card (S j)) ε)⁻¹ :=
      inv_pos.2 (Finset.prod_pos fun j _ => zf_pos _ (hn j) ε hε0)
    have h1 := W_eq Φ π' ε
    have h2 := W_eq Φ πs ε
    rw [strat_swap] at h1
    have : (⟨fun _ => Φ⟩ : NFGame ι S).expUtil i (Function.update x i y) ≤
        (⟨fun _ => Φ⟩ : NFGame ι S).expUtil i x := by
      unfold NFGame.expUtil
      change ∑ s : (∀ i, S i), (∏ j, Function.update (strat πs ε) i y j (s j)) * Φ s ≤ _
      rw [h1]; change _ ≤ ∑ s : (∀ i, S i), (∏ j, strat πs ε j (s j)) * Φ s
      rw [h2]
      exact mul_le_mul_of_nonneg_left hle hpos.le
    linarith

end ProperEqExtensive.PPE


open Filter Topology Polynomial

namespace ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

theorem exists_eventual_max (Φ : (∀ i, S i) → ℝ) [∀ i, Nonempty (S i)] :
    ∃ πs : Ords S, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ ε ∈ Set.Ioo 0 u, ∀ π : Ords S,
      (Qp Φ π).eval ε ≤ (Qp Φ πs).eval ε := by
  haveI : Nonempty (Ords S) := ⟨fun i => Fintype.equivFin (S i)⟩
  set R : Ords S → Ords S → Prop := fun π π' => ∀ᶠ ε in 𝓝[>] (0:ℝ), (Qp Φ π).eval ε ≤ (Qp Φ π').eval ε
  obtain ⟨πs, hπs⟩ := exists_top R (fun a => Eventually.of_forall fun _ => le_rfl)
    (fun a b => by
      rcases poly_sign_eventually (Qp Φ b - Qp Φ a) with h | h
      · left; filter_upwards [h] with ε hε; simp only [eval_sub] at hε; linarith
      · right; filter_upwards [h] with ε hε; simp only [eval_sub] at hε; linarith)
    (fun a b c hab hbc => by filter_upwards [hab, hbc] with ε h1 h2; linarith)
  have hall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ π, (Qp Φ π).eval ε ≤ (Qp Φ πs).eval ε :=
    Filter.eventually_all.2 hπs
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hall
  refine ⟨πs, min u 1, lt_min hu one_pos, min_le_right _ _, fun ε hε π => ?_⟩
  exact hsub ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ π

theorem strat_tendsto (π : Ords S) [∀ i, Nonempty (S i)] (i : ι) (a : S i) :
    Tendsto (fun ε => strat π ε i a) (𝓝 0)
      (𝓝 (pureMixed ((π i).symm ⟨0, Fintype.card_pos⟩) a)) := by
  have hn : 0 < Fintype.card (S i) := Fintype.card_pos
  have hz0 : zf (Fintype.card (S i)) 0 = 1 := by
    unfold zf
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro k _ hk
      have : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [this]
    · simp
  have hcont : Continuous (fun ε : ℝ => zf (Fintype.card (S i)) ε) := by unfold zf; fun_prop
  have h := ((continuous_pow (π i a : ℕ)).tendsto 0).div (hcont.tendsto 0) (by rw [hz0]; norm_num)
  rw [hz0, div_one] at h
  have h' : Tendsto (fun ε => strat π ε i a) (𝓝 0) (𝓝 ((0:ℝ) ^ (π i a : ℕ))) := h
  have hv : pureMixed ((π i).symm ⟨0, hn⟩) a = (0:ℝ) ^ (π i a : ℕ) := by
    unfold pureMixed
    by_cases ha : a = (π i).symm ⟨0, hn⟩
    · have : (π i a : ℕ) = 0 := by rw [ha]; simp
      rw [if_pos ha, this, pow_zero]
    · have : (π i a : ℕ) ≠ 0 := by
        intro h0; apply ha; rw [Equiv.eq_symm_apply]; exact Fin.ext h0
      rw [if_neg ha, zero_pow this]
  rw [hv]; exact h'


theorem pure_proper_of_potential' (G : NFGame ι S) [∀ i, Nonempty (S i)]
    (hpot : ∃ Φ : (∀ i, S i) → ℝ, ∀ i s a,
      G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    ∃ s : ∀ i, S i, G.IsProperEq (fun i => pureMixed (s i)) := by
  obtain ⟨Φ, hΦ⟩ := hpot
  obtain ⟨πs, u, hu0, hu1, hmax⟩ := exists_eventual_max Φ (S := S)
  refine ⟨fun i => (πs i).symm ⟨0, Fintype.card_pos⟩, ?_⟩
  set εt : ℕ → ℝ := fun t => u / 2 * (1 / ((t : ℝ) + 1))
  have hεt0 : ∀ t, 0 < εt t := fun t => by positivity
  have hεtu : ∀ t, εt t < u := fun t => by
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(t.cast_nonneg : (0:ℝ) ≤ t)]
    calc εt t ≤ u / 2 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ < u := by linarith
  have hlim : Tendsto εt atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (u / 2)
    rw [mul_zero] at this; exact this
  refine ⟨fun t => strat πs (εt t), εt, hεt0, hlim, ?_, fun t => ?_⟩
  · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun a => ?_
    exact (strat_tendsto πs i a).comp hlim
  · exact eps_proper_of_max G Φ hΦ πs (εt t) (hεt0 t) (lt_of_lt_of_le (hεtu t) hu1)
      (fun π => hmax (εt t) ⟨hεt0 t, hεtu t⟩ π)

end ProperEqExtensive.PPE

open ProperEqExtensive NFGame Classical in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) [∀ i, Nonempty (S i)]
    (hpot : ∃ Φ : (∀ i, S i) → ℝ, ∀ i s a,
      G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) :
    ∃ s : ∀ i, S i, G.IsProperEq (fun i => pureMixed (s i)) :=
  ProperEqExtensive.PPE.pure_proper_of_potential' G hpot
