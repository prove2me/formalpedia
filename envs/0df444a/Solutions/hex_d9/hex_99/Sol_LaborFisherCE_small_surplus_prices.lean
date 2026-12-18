-- Prove2me | solution 1 for LaborFisherCE.small_surplus_prices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:12:59.601654+00:00
-- url     : https://prove2.me/submissions/bd06f0de-a4e3-4a0e-8182-32adb6ab4743

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
import Theorems.hex_81.hex_15.Thm_Hall_fractional_supply_demand
open LaborFisherCE Finset Classical

private lemma weightedHall {n m : ℕ} (R : Fin n → Fin m → Prop) (B : Fin n → ℕ)
    (E : Fin m → ℝ) (hE : ∀ j, 0 ≤ E j) (total : ∑ j, E j = ∑ i, (B i : ℝ))
    (hall : ∀ F : Finset (Fin n), ∑ i ∈ F, (B i : ℝ) ≤
      ∑ j ∈ univ.filter (fun j => ∃ i ∈ F, R i j), E j) :
    ∃ f : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ f i j) ∧ (∀ i j, ¬ R i j → f i j = 0) ∧
    (∀ i, ∑ j, f i j = B i) ∧ ∀ j, ∑ i, f i j = E j := by
  classical
  let X := Σ i, Fin (B i)
  let G (x : X) (j : Fin m) := R x.1 j
  have htot : ∑ j, E j = (Fintype.card X : ℝ) := by simp [X,total]
  have H (F : Finset X) : (F.card : ℝ) ≤ ∑ j ∈ univ.filter (fun j => ∃ x ∈ F, G x j), E j := by
    let A := F.image Sigma.fst
    have hsub : F ⊆ A.sigma (fun i => (univ : Finset (Fin (B i)))) :=
      fun x hx => mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    have hcard := card_le_card hsub
    change F.card ≤ (A.sigma (fun i => (univ : Finset (Fin (B i))))).card at hcard
    simp only [Finset.card_sigma,card_univ,Fintype.card_fin] at hcard
    have eq (j) : (∃ x ∈ F, G x j) ↔ ∃ i ∈ A, R i j := by
      constructor
      · rintro ⟨x,hx,h⟩
        exact ⟨x.1,mem_image_of_mem _ hx,h⟩
      · rintro ⟨i,hi,h⟩
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact ⟨x,hx,h⟩
    simp_rw [eq]
    exact (show (F.card : ℝ) ≤ ∑ i ∈ A, (B i : ℝ) by exact_mod_cast hcard).trans (hall A)
  obtain ⟨f,hn,hz,hrow,hcol⟩ := Hall.fractional_supply_demand G E hE htot H
  refine ⟨fun i j => ∑ t : Fin (B i), f ⟨i,t⟩ j,fun i j => sum_nonneg fun _ _ => hn _ _,?_,?_,?_⟩
  · intro i j h
    exact sum_eq_zero fun t _ => hz _ _ h
  · intro i
    rw [sum_comm]
    simp [hrow]
  · intro j
    simpa [Fintype.sum_sigma,X] using hcol j

private lemma hall_of_small {n m k} {M : LinearMarket n m k} {s : AlgState n m k}
    (hk : 0 < k) (hi : M.IntegralEndowments)
    (hn : ∀ i l, 0 ≤ s.b i l) (he : ∀ j l, 0 ≤ s.e j l)
    (hb : ∀ i, ∑ l, s.b i l = M.B i) (hw : ∀ j, ∑ l, s.e j l = M.E j)
    (hsb : ∀ i l, 0 < s.b i l → IsMBB M.v s.p i l)
    (hse : ∀ j l, 0 < s.e j l → IsMPB M.c s.p l j)
    (hsmall : ∀ l, surplus s.b s.e l < 1/(k:ℝ)) (F : Finset (Fin n)) :
    ∑ i ∈ F, M.B i ≤ ∑ j ∈ univ.filter
      (fun j => ∃ i ∈ F, ∃ l, IsMBB M.v s.p i l ∧ IsMPB M.c s.p l j), M.E j := by
  classical
  let L := univ.filter fun l => ∃ i ∈ F, IsMBB M.v s.p i l
  let N := univ.filter fun j => ∃ i ∈ F, ∃ l, IsMBB M.v s.p i l ∧ IsMPB M.c s.p l j
  have A : ∑ i ∈ F, M.B i ≤ ∑ l ∈ L, ∑ i, s.b i l := by
    simp_rw [← hb]
    rw [sum_comm]
    calc
      _ = ∑ l ∈ L, ∑ i ∈ F, s.b i l := by
        symm
        apply sum_subset (subset_univ _)
        intro l _ hl
        apply sum_eq_zero
        intro i hif
        apply le_antisymm _ (hn i l)
        exact le_of_not_gt fun h => hl (mem_filter.mpr ⟨mem_univ _,i,hif,hsb i l h⟩)
      _ ≤ _ := sum_le_sum fun l _ => sum_le_univ_sum_of_nonneg fun i => hn i l
  have C : ∑ l ∈ L, ∑ j, s.e j l ≤ ∑ j ∈ N, M.E j := by
    rw [sum_comm]
    calc
      _ = ∑ j ∈ N, ∑ l ∈ L, s.e j l := by
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        apply sum_eq_zero
        intro l hl
        obtain ⟨i,hif,hil⟩ := (mem_filter.mp hl).2
        apply le_antisymm _ (he j l)
        exact le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,i,hif,l,hil,hse j l h⟩)
      _ ≤ _ := sum_le_sum fun j _ => (sum_le_univ_sum_of_nonneg (fun l => he j l)).trans (hw j).le
  have D : ∑ l ∈ L, surplus s.b s.e l < 1 := by
    by_cases hx : L.Nonempty
    · have H := sum_lt_sum_of_nonempty hx (fun l _ => hsmall l)
      simp only [sum_const,nsmul_eq_mul] at H
      have hcard : (L.card : ℝ) ≤ k := by exact_mod_cast (card_le_univ L).trans_eq (Fintype.card_fin k)
      exact H.trans_le (by rw [← mul_div_assoc,mul_one]; exact (div_le_one (by exact_mod_cast hk)).mpr hcard)
    · simp [not_nonempty_iff_eq_empty.mp hx]
  simp only [surplus,sum_sub_distrib] at D
  choose B hB using hi.1
  choose E hE using hi.2
  have H : ∑ i ∈ F, M.B i < ∑ j ∈ N, M.E j + 1 := by linarith
  change ∑ i ∈ F, M.B i ≤ ∑ j ∈ N, M.E j
  simp_rw [hB,hE] at H ⊢
  have hi' : ∑ i ∈ F, B i < ∑ j ∈ N, E j + 1 := by exact_mod_cast H
  exact_mod_cast (Int.lt_add_one_iff.mp hi')

private lemma realize {n m k} (M : LinearMarket n m k) (hM : M.Standing) {p : Fin k → ℝ}
    (hp : ∀ l, 0 < p l) (f : Fin n → Fin m → ℝ) (hn : ∀ i j, 0 ≤ f i j)
    (r : Fin n → Fin m → Fin k)
    (hr : ∀ i j, 0 < f i j → IsMBB M.v p i (r i j) ∧ IsMPB M.c p (r i j) j)
    (hb : ∀ i, ∑ j, f i j = M.B i) (he : ∀ j, ∑ i, f i j = M.E j) : M.IsCEPrice p := by
  classical
  haveI : NeZero k := ⟨hM.1.2.2.1.ne'⟩
  let q i j l := if l = r i j then f i j / p l else 0
  have hq i j l : 0 ≤ q i j l := by dsimp [q]; split <;> first | exact div_nonneg (hn _ _) (hp _).le | rfl
  have val (a : Fin k → ℝ) (i j) : (∑ l, a l * q i j l) = (a (r i j)/p (r i j))*f i j := by
    simp [q,mul_ite]
    ring
  let x i l := ∑ j, q i j l
  let y j l := ∑ i, q i j l
  have vx (a : Fin k → ℝ) i : linFun a (x i) = ∑ j, (a (r i j)/p (r i j))*f i j := by
    simp only [linFun,x,mul_sum]
    rw [sum_comm]
    simp_rw [val]
  have vy (a : Fin k → ℝ) j : linFun a (y j) = ∑ i, (a (r i j)/p (r i j))*f i j := by
    simp only [linFun,y,mul_sum]
    rw [sum_comm]
    simp_rw [val]
  have cx i : cost p (x i) = M.B i := by simpa [linFun,cost, (hp _).ne',hb] using vx p i
  have cy j : cost p (y j) = M.E j := by simpa [linFun,cost, (hp _).ne',he] using vy p j
  refine ⟨x,y,fun l => (hp l).le,?_,?_,fun l => sum_comm⟩
  · intro i
    refine ⟨⟨fun l => sum_nonneg fun j _ => hq i j l,(cx i).le⟩,?_⟩
    intro z hz
    obtain ⟨l,_,hl⟩ := exists_max_image univ (fun l => M.v i l / p l) univ_nonempty
    let a := M.v i l / p l
    have hscore t : M.v i t ≤ a * p t := (div_le_iff₀ (hp t)).mp (hl t (mem_univ _))
    have hopt j : M.v i (r i j) / p (r i j) * f i j = a * f i j := by
      rcases (hn i j).eq_or_lt with h|h
      · simp [← h]
      · rw [le_antisymm (hl _ (mem_univ _)) ((hr i j h).1 l)]
    change linFun (M.v i) z ≤ linFun (M.v i) (x i)
    rw [vx]
    simp_rw [hopt,← mul_sum,hb]
    calc
      _ ≤ a * cost p z := by
        simp only [linFun,cost,mul_sum,← mul_assoc]
        exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hscore t) (hz.1 t)
      _ ≤ _ := mul_le_mul_of_nonneg_left hz.2 (div_nonneg (hM.2.1 _ _) (hp _).le)
  · intro j
    refine ⟨⟨fun l => sum_nonneg fun i _ => hq i j l,(cy j).ge⟩,?_⟩
    intro z hz
    obtain ⟨l,_,hl⟩ := exists_min_image univ (fun l => M.c j l / p l) univ_nonempty
    let a := M.c j l / p l
    have hscore t : a * p t ≤ M.c j t := (le_div_iff₀ (hp t)).mp (hl t (mem_univ _))
    have hopt i : M.c j (r i j) / p (r i j) * f i j = a * f i j := by
      rcases (hn i j).eq_or_lt with h|h
      · simp [← h]
      · rw [le_antisymm ((hr i j h).2 l) (hl _ (mem_univ _))]
    change linFun (M.c j) (y j) ≤ linFun (M.c j) z
    rw [vy]
    simp_rw [hopt,← mul_sum,he]
    calc
      _ ≤ a * cost p z := mul_le_mul_of_nonneg_left hz.2 (div_nonneg (hM.2.2 _ _) (hp _).le)
      _ ≤ _ := by
        simp only [linFun,cost,mul_sum,← mul_assoc]
        exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hscore t) (hz.1 t)

theorem solution {n m k} (M : LinearMarket n m k) (hM : M.Standing)
    (hi : M.IntegralEndowments) (s : AlgState n m k) (hp : ∀ l, 0 < s.p l)
    (hn : ∀ i l, 0 ≤ s.b i l) (he : ∀ j l, 0 ≤ s.e j l)
    (hb : ∀ i, ∑ l, s.b i l = M.B i) (hw : ∀ j, ∑ l, s.e j l = M.E j)
    (hsb : ∀ i l, 0 < s.b i l → IsMBB M.v s.p i l)
    (hse : ∀ j l, 0 < s.e j l → IsMPB M.c s.p l j)
    (hsmall : ∀ l, surplus s.b s.e l < 1/(k:ℝ)) : M.IsCEPrice s.p := by
  classical
  haveI : NeZero k := ⟨hM.1.2.2.1.ne'⟩
  choose v hv using hi.1
  let B (i) := (v i).toNat
  have hB i : (B i : ℝ) = M.B i := by
    rw [hv]
    have h : 0 ≤ (v i : ℝ) := by rw [← hv]; exact (hM.1.2.2.2.1 i).le
    have h' : 0 ≤ v i := by exact_mod_cast h
    exact_mod_cast Int.toNat_of_nonneg h'
  let R i j := ∃ l, IsMBB M.v s.p i l ∧ IsMPB M.c s.p l j
  obtain ⟨f,hf,hz,hrow,hcol⟩ := weightedHall R B M.E (fun j => (hM.1.2.2.2.2.1 j).le)
    (by simp_rw [hB]; exact hM.1.2.2.2.2.2.symm) (by
      intro F
      simpa [hB,R] using hall_of_small hM.1.2.2.1 hi hn he hb hw hsb hse hsmall F)
  let r i j := if h : R i j then h.choose else (0 : Fin k)
  apply realize M hM hp f hf r _ (fun i => (hrow i).trans (hB i)) hcol
  intro i j h
  have H : R i j := by by_contra hn; exact h.ne' (hz i j hn)
  simpa [r,H] using H.choose_spec
