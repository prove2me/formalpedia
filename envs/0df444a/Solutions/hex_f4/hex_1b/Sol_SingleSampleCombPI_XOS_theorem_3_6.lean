-- Prove2me | solution 1 for SingleSampleCombPI.XOS.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:38.995892+00:00
-- url     : https://prove2.me/submissions/508a503b-7d2a-4be3-b06b-bfbad7ca660e

import Mathlib
import Definitions.hex_59.hex_08.Def_SingleSampleCombPI_XOS_Online

open SingleSampleCombPI.XOS

open scoped ENNReal

open MeasureTheory

private lemma dom01 {A : Regime} {x : ℝ} (hx : x ∈ A.dom) : x ∈ Set.Icc (0:ℝ) 1 := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp
  | divisible => exact hx

private lemma oneDom (A : Regime) : (1:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]

private lemma splitDom {A : Regime} {c x : ℝ} (hc : c ∈ A.dom) (hx : x ∈ A.dom) :
    min c x ∈ A.dom ∧ c - min c x ∈ A.dom := by
  cases A with
  | indivisible =>
    simp only [Regime.dom, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
    rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num [Regime.dom]
  | divisible =>
    have h := le_min (dom01 hc).1 (dom01 hx).1
    exact ⟨⟨h, (min_le_left _ _).trans (dom01 hc).2⟩,
      ⟨sub_nonneg.mpr (min_le_left _ _), (sub_le_self _ h).trans (dom01 hc).2⟩⟩

private lemma pack {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hx : ∀ i, x i ∈ A.dom)
    (s : Finset (Fin n)) (c : ℝ) (hc : c ∈ A.dom) :
    ∃ y : Fin n → ℝ, (∀ i ∈ s, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i ∈ s, y i) ≤ c ∧
      ∀ w : ℝ, (∑ i ∈ s, y i * (if w ≤ p i then 1 else 0)) =
        min c (∑ i ∈ s, x i * (if w ≤ p i then 1 else 0)) := by
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s p hs
      obtain ⟨hm, hr⟩ := splitDom hc (hx i)
      obtain ⟨z, hz, hsum, heq⟩ := ih (s.erase i) (Finset.erase_ssubset hi) _ hr
      let y := Function.update z i (min c (x i))
      have same (k) (hk : k ∈ s.erase i) : y k = z k :=
        Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have yi : y i = min c (x i) := Function.update_self _ _ _
      refine ⟨y, ?_, ?_, ?_⟩
      · intro k hk
        by_cases h : k = i
        · subst k; rw [yi]; exact ⟨hm, min_le_right _ _⟩
        · have t := Finset.mem_erase.mpr ⟨h, hk⟩
          rw [same k t]; exact hz k t
      · rw [← Finset.sum_erase_add _ _ hi, yi, Finset.sum_congr rfl same]
        exact le_sub_iff_add_le.mp hsum
      · intro w
        rw [← Finset.sum_erase_add _ (fun k => y k * (if w ≤ p k then 1 else 0)) hi,
          ← Finset.sum_erase_add _ (fun k => x k * (if w ≤ p k then 1 else 0)) hi,
          Finset.sum_congr rfl (show ∀ k ∈ s.erase i, y k * (if w ≤ p k then 1 else 0) =
            z k * (if w ≤ p k then 1 else 0) from fun k hk => by rw [same k hk]), heq, yi]
        let R := ∑ k ∈ s.erase i, x k * (if w ≤ p k then 1 else 0)
        change min (c - min c (x i)) R + _ = min c (R + _)
        split_ifs with h
        · have hn : 0 ≤ R := Finset.sum_nonneg fun k _ =>
            mul_nonneg (dom01 (hx k)).1 (by split <;> norm_num)
          simp only [mul_one, min_def]
          split_ifs <;> linarith
        · have hz' : R = 0 := Finset.sum_eq_zero fun k hk => by
            rw [if_neg (mt (fun h' => h'.trans (hmax k (Finset.mem_of_mem_erase hk))) h), mul_zero]
          simp [hz', min_eq_right (dom01 hc).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨x, by simp, by simpa using (dom01 hc).1, by simp [min_eq_right (dom01 hc).1]⟩

private noncomputable def mass {n : ℕ} (p x : Fin n → ℝ) (w : ℝ) : ℝ :=
  ∑ i, x i * (if w ≤ p i then 1 else 0)

private lemma linearCake {n : ℕ} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    IntegrableOn (mass p x) (Set.Ioi 0) ∧
    (∫ w in Set.Ioi (0:ℝ), mass p x w) = ∑ i, p i * x i := by
  let f := fun i => (Set.Iic (p i)).indicator (fun _ => x i)
  have hf : ∀ i ∈ Finset.univ, IntegrableOn (f i) (Set.Ioi (0:ℝ)) := by
    intro i _
    apply (integrable_indicator_iff measurableSet_Iic).mpr
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
    simp [Real.volume_Ioc]
  have eq : mass p x = fun w => ∑ i, f i w := by
    funext w
    simp [mass, f, Set.indicator, mul_ite]
  rw [eq]
  refine ⟨integrable_finsetSum _ hf, ?_⟩
  rw [integral_finsetSum _ hf]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left (hp i), smul_eq_mul]

private noncomputable def cake {n : ℕ} (p x : Fin n → ℝ) (c : ℝ) : ℝ :=
  ∫ w in Set.Ioi (0:ℝ), min c (mass p x w)

private lemma best {n : ℕ} {A : Regime} (p x : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hx : ∀ i, x i ∈ A.dom) (c : ℝ) (hc : c ∈ A.dom) :
    IntegrableOn (fun w => min c (mass p x w)) (Set.Ioi 0) ∧
    (∃ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) ∧ (∑ i, y i) ≤ c ∧
      cake p x c = ∑ i, p i * y i) ∧
    ∀ y : Fin n → ℝ, (∀ i, y i ∈ A.dom ∧ y i ≤ x i) → (∑ i, y i) ≤ c →
      (∑ i, p i * y i) ≤ cake p x c := by
  obtain ⟨y, hy, hs, heq⟩ := pack p x hx Finset.univ c hc
  have h : (fun w => min c (mass p x w)) = mass p y := (funext heq).symm
  unfold cake
  rw [h]
  refine ⟨(linearCake p y hp).1, ⟨y, fun i => hy i (Finset.mem_univ _), hs,
    (linearCake p y hp).2⟩, ?_⟩
  intro z hz ht
  rw [← (linearCake p z hp).2]
  refine integral_mono (linearCake p z hp).1 (linearCake p y hp).1 ?_
  intro w
  rw [← h]
  apply le_min
  · apply le_trans _ ht
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (dom01 (hz i).1).1 (by split <;> norm_num)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i).2 (by split <;> norm_num)

private lemma fdCake {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hp : ∀ i j, 0 ≤ (b i).q (x i) j) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, cake (fun i => (b i).q (x i) j) (fun i => x i j) 1 := by
  let p := fun j i => (b i).q (x i) j
  let a := fun j i => x i j
  have opt (j) := best (p j) (a j) (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  choose y hy hs hv using fun j => (opt j).2.1
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i j => y j i, ⟨fun i j => (hy j i).1, hs⟩, fun i j => (hy j i).2, ?_⟩
    unfold dot
    rw [Finset.sum_comm (f := fun i j => (b i).q (x i) j * y j i)]
    exact Finset.sum_congr rfl fun j _ => hv j
  · rintro _ ⟨z, hz, hz', rfl⟩
    unfold dot
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => (opt j).2.2 (fun i => z i j)
      (fun i => ⟨hz.1 i j, hz' i j⟩) (hz.2 j)



private lemma decompose {n m : ℕ} {A : Regime} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (hb : ∀ i, (b i).Valid A) (hx : ∀ i, InDom A (x i)) :
    FD A b x = ∑ j, itemOpt A (itemsAt b x j) := by
  have hp (i j) := ((hb i).2 _ (hx i)).1 j
  rw [fdCake b x hp hx]
  apply Finset.sum_congr rfl
  intro j _
  have h := best _ _ (fun i => hp i j) (fun i => hx i j) 1 (oneDom A)
  obtain ⟨y, hy, hs, heq⟩ := h.2.1
  symm
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨y, ⟨hy, hs⟩, heq⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h.2.2 z hz.1 hz.2



private lemma avgConst {X : Type} [Fintype X] [Nonempty X] (c : ℝ≥0∞) :
    avg (fun _ : X => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_mul]

private lemma avgLe {X : Type} [Fintype X] {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_right (Finset.sum_le_sum fun x _ => h x) _

private lemma avgMul {X : Type} [Fintype X] (a : ℝ≥0∞) (f : X → ℝ≥0∞) :
    a * avg f = avg (fun x => a * f x) := by
  unfold avg
  rw [mul_left_comm, Finset.mul_sum]

private lemma avgSum {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ≥0∞) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma avgSwap {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → ℝ≥0∞) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  simp only [← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

private lemma avgInvar {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → ℝ≥0∞) (e : Y → Equiv.Perm X) :
    avg f = avg (fun x => avg (fun y => f (e y x))) := by
  rw [avgSwap]
  have eq (y : Y) : avg (fun x => f (e y x)) = avg f := by unfold avg; rw [Equiv.sum_comp]
  simp_rw [eq]
  exact (avgConst _).symm

private lemma pushAdd {Ω : Type} (p : RandomSource Ω) (f g : Ω → ℝ≥0∞) :
    pexp p f + pexp p g ≤ pexp p (fun w => f w + g w) := by
  letI := p.space
  exact le_lintegral_add _ _

private lemma pushConst {Ω : Type} (p : RandomSource Ω) (a : ℝ≥0∞) : pexp p (fun _ => a) = a := by
  letI := p.space
  letI := p.isProbability
  rw [pexp, lintegral_const, measure_univ, mul_one]

private lemma pushMul {Ω : Type} (p : RandomSource Ω) (a : ℝ≥0∞) (f : Ω → ℝ≥0∞) :
    a * pexp p f ≤ pexp p (fun w => a * f w) := by
  letI := p.space
  exact lintegral_const_mul_le _ _

private lemma pushLe {Ω : Type} (p : RandomSource Ω) {f g : Ω → ℝ≥0∞}
    (h : ∀ w, f w ≤ g w) : pexp p f ≤ pexp p g := by
  letI := p.space
  exact lintegral_mono h

private lemma piLe {Ω : Type} (p : RandomSource Ω) {m : ℕ} {f g : (Fin m → Ω) → ℝ≥0∞}
    (h : ∀ w, f w ≤ g w) : pexpPi p f ≤ pexpPi p g := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    rw [pexpPi, pexpPi]
    exact pushLe _ fun w => ih fun rest => h _

private lemma piAdd {Ω : Type} (p : RandomSource Ω) {m : ℕ} (f g : (Fin m → Ω) → ℝ≥0∞) :
    pexpPi p f + pexpPi p g ≤ pexpPi p (fun w => f w + g w) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [pexpPi, pexpPi, pexpPi]
    exact (pushAdd _ _ _).trans (pushLe _ fun w => ih _ _)

private lemma piMul {Ω : Type} (p : RandomSource Ω) {m : ℕ} (a : ℝ≥0∞)
    (f : (Fin m → Ω) → ℝ≥0∞) : a * pexpPi p f ≤ pexpPi p (fun w => a * f w) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [pexpPi, pexpPi]
    exact (pushMul _ _ _).trans (pushLe _ fun w => ih _)

private lemma piConst {Ω : Type} (p : RandomSource Ω) (m : ℕ) (a : ℝ≥0∞) :
    pexpPi p (m := m) (fun _ => a) = a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pexpPi]; simp only [ih, pushConst]

private lemma piOne {Ω : Type} (p : RandomSource Ω) {m : ℕ} (j : Fin m) (f : Ω → ℝ≥0∞) :
    pexp p f = pexpPi p (m := m) (fun w => f (w j)) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [pexpPi]
    cases j using Fin.cases with
    | zero => simp only [Fin.cons_zero, piConst]
    | succ j => simp only [Fin.cons_succ, ← ih j, pushConst]

private lemma piSum {Ω I : Type} (p : RandomSource Ω) {m : ℕ} (s : Finset I)
    (f : I → (Fin m → Ω) → ℝ≥0∞) :
    (∑ i ∈ s, pexpPi p (f i)) ≤ pexpPi p (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piConst]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (piAdd _ _ _)

private lemma piAvg {Ω I : Type} [Fintype I] (p : RandomSource Ω) {m : ℕ}
    (f : I → (Fin m → Ω) → ℝ≥0∞) :
    avg (fun i => pexpPi p (f i)) ≤ pexpPi p (fun w => avg (fun i => f i w)) :=
  (mul_le_mul_right (piSum p Finset.univ f) _).trans (piMul _ _ _)

private lemma pushAvg {Ω I : Type} [Fintype I] (p : RandomSource Ω)
    (f : I → Ω → ℝ≥0∞) :
    avg (fun i => pexp p (f i)) ≤ pexp p (fun w => avg (fun i => f i w)) := by
  have aux (s : Finset I) : (∑ i ∈ s, pexp p (f i)) ≤ pexp p (fun w => ∑ i ∈ s, f i w) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [pushConst]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (add_le_add_right ih _).trans (pushAdd _ _ _)
  exact (mul_le_mul_right (aux Finset.univ) _).trans (pushMul _ _ _)

private abbrev PermArray (n k : ℕ) := Fin n → Equiv.Perm (Fin k)

private noncomputable def proposal {A : Regime} {n m : ℕ} (P : PAlloc A n m) (ω : P.Ω)
    (sc r : Fin n → Buyer m) : Fin n → Vec m := fun i => (P.loc ω sc i (r i)).1

private lemma proposalDom {A : Regime} {n m : ℕ} (P : PAlloc A n m) (ω : P.Ω)
    (sc r : Fin n → Buyer m) (i) : InDom A (proposal P ω sc r i) := (P.loc ω sc i (r i)).2

private lemma itemGood {A : Regime} {n m : ℕ} (P : PAlloc A n m) (ω : P.Ω)
    (sc : Fin n → Buyer m) (b : Buyer m) (h : b.Valid A) (i : Fin n) (j : Fin m) :
    ItemValid A (itemOf b (P.loc ω sc i b).1 j) :=
  ⟨(h.2 _ (P.loc ω sc i b).2).1 j, (P.loc ω sc i b).2 j⟩

private lemma feasibleOne {A : Regime} {n m k : ℕ} (P : PAlloc A n m) (S : KSPI A n k)
    (hv : S.Valid) (ω : P.Ω) (w : Fin m → S.Ω) (ρ : Equiv.Perm (Fin n))
    (sc : Fin n → Buyer m) (s : Fin k → Fin n → Buyer m) (r : Fin n → Buyer m)
    (hs : ∀ t i, (s t i).Valid A) (hr : ∀ i, (r i).Valid A) :
    Feasible A (alg1 P S ω w ρ sc s r) ∧ alg1 P S ω w ρ sc s r ≤ proposal P ω sc r := by
  have h (j : Fin m) := hv (w j) _ ρ _
    (fun t i => itemGood P ω sc _ (hs t i) i j) (fun i => itemGood P ω sc _ (hr i) i j)
  exact ⟨⟨fun i j => ((h j).1 i).1, fun j => (h j).2⟩, fun i j => ((h j).1 i).2⟩

private lemma optNN {A : Regime} {n : ℕ} (r : Fin n → Item) (hr : ∀ i, ItemValid A (r i)) :
    0 ≤ itemOpt A r := by
  apply le_csSup
  · refine ⟨∑ i, (r i).1 * (r i).2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy.1 i).2 (hr i).1
  · have hz : (0:ℝ) ∈ A.dom := by cases A <;> simp [Regime.dom]
    exact ⟨fun _ => 0, ⟨fun i => ⟨hz, (dom01 (hr i).2).1⟩, by simp⟩, by simp⟩

private lemma supportSum {A : Regime} {n m : ℕ} (r : Fin n → Buyer m) (x y : Fin n → Vec m)
    (hr : ∀ i, (r i).Valid A) (hx : ∀ i, InDom A (x i)) (hy : Feasible A y) (hle : y ≤ x) :
    (∑ j, ENNReal.ofReal (∑ i, (r i).q (x i) j * y i j)) ≤
      ENNReal.ofReal (∑ i, (r i).v (y i)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (((hr i).2 _ (hx i)).1 j) (dom01 (hy.1 i j)).1), Finset.sum_comm]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
    ((hr i).2 _ (hx i)).2.2 _ (hy.1 i) (hle i))

private lemma fixed {A : Regime} {n m k : ℕ} (P : PAlloc A n m) (S : KSPI A n k)
    (hv : S.Valid) (ω : P.Ω) (ρ : Equiv.Perm (Fin n)) {β : ℝ} (hc : S.Competitive β ρ)
    (sc : Fin n → Buyer m) (V : Fin n → Fin (k+1) → Buyer m) (hV : ∀ i t, (V i t).Valid A) :
    ENNReal.ofReal β * avg (fun σ : PermArray n (k+1) =>
      ENNReal.ofReal (FD A (gogReal V σ) (proposal P ω sc (gogReal V σ)))) ≤
    pexpPi S.seed (fun w : Fin m → S.Ω => avg (fun σ : PermArray n (k+1) =>
      ENNReal.ofReal (∑ i, (gogReal V σ i).v (alg1 P S ω w ρ sc (gogSamples V σ) (gogReal V σ) i)))) := by
  let U := fun (j : Fin m) i t => itemOf (V i t) (P.loc ω sc i (V i t)).1 j
  have good (j i t) := itemGood P ω sc _ (hV i t) i j
  let R := fun (j : Fin m) (z : S.Ω) (σ : PermArray n (k+1)) =>
    ENNReal.ofReal (∑ i, (gogReal (U j) σ i).1 * spiRun S z (gogSamples (U j) σ) ρ (gogReal (U j) σ) i)
  let O := fun (σ : PermArray n (k+1)) (j : Fin m) => ENNReal.ofReal (itemOpt A (gogReal (U j) σ))
  have hr (σ : PermArray n (k+1)) (i) : (gogReal V σ i).Valid A := hV i _
  have eq (σ : PermArray n (k+1)) : ENNReal.ofReal (FD A (gogReal V σ) (proposal P ω sc (gogReal V σ))) =
      ∑ j, O σ j := by
    rw [decompose _ _ (hr σ) (proposalDom P ω sc _)]
    exact ENNReal.ofReal_sum_of_nonneg (fun j _ => optNN (gogReal (U j) σ) (fun i => good j i _))
  simp_rw [eq]
  rw [avgSum O, Finset.mul_sum]
  have bound (j : Fin m) : ENNReal.ofReal β * avg (fun σ => O σ j) ≤
      pexpPi S.seed (m := m) (fun w => avg (R j (w j))) := by
    rw [← piOne S.seed j (fun z => avg (R j z))]
    exact hc.2 (U j) (good j)
  refine (Finset.sum_le_sum (fun j _ => bound j)).trans ?_
  refine (piSum S.seed Finset.univ (fun j w => avg (R j (w j)))).trans ?_
  apply piLe
  intro w
  rw [← avgSum (fun σ j => R j (w j) σ)]
  apply avgLe
  intro σ
  have a := feasibleOne P S hv ω w ρ sc (gogSamples V σ) (gogReal V σ)
    (fun t i => hV i _) (hr σ)
  exact supportSum _ _ _ (hr σ) (proposalDom P ω sc _) a.1 a.2

private abbrev Toss (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

private def both {n : ℕ} (i : Fin n) (p : Toss n) : Toss n :=
  (Function.update p.1 i (!p.1 i), Function.update p.2 i (!p.2 i))

private lemma twice {n : ℕ} (i : Fin n) (p : Toss n) : both i (both i p) = p := by simp [both]

private def flipBoth {n : ℕ} (i : Fin n) : Equiv.Perm (Toss n) :=
  ⟨both i, both i, twice i, twice i⟩

private noncomputable def prob {n : ℕ} (q : ℝ) (p : Toss n) : ℝ :=
  ∏ i, bernW q (p.2 i)

private lemma probNN {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (p : Toss n) : 0 ≤ prob q p :=
  Finset.prod_nonneg fun i _ => by unfold bernW; split <;> [exact hq.1; exact sub_nonneg.mpr hq.2]

private lemma portion {n : ℕ} (q : ℝ) (p : Toss n) (i : Fin n) (h : p.2 i = false) :
    (1 - q) * (prob q p + prob q (both i p)) = prob q p := by
  have he : (∏ j ∈ Finset.univ.erase i, bernW q ((both i p).2 j)) =
      ∏ j ∈ Finset.univ.erase i, bernW q (p.2 j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [both, (Finset.mem_erase.mp hj).1]
  unfold prob
  rw [← Finset.prod_erase_mul _ (fun j => bernW q (p.2 j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => bernW q ((both i p).2 j)) (Finset.mem_univ i), he]
  simp only [both, Function.update_self, h, Bool.not_false, bernW, Bool.false_eq_true, if_false, if_true]
  ring

private noncomputable def cap {n : ℕ} (f : Toss n → Fin n → ℝ) (s : Finset (Fin n)) (p : Toss n) :=
  min 1 (∑ j ∈ s, f p j)

private lemma cappedSplit {n : ℕ} (π : Equiv.Perm (Fin n)) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (x z : Toss n → Fin n → ℝ) (hx : ∀ p i, 0 ≤ x p i) (hz : ∀ p i, 0 ≤ z p i)
    (ht : ∀ p i, p.2 i = true → x p i = 0) (hf : ∀ p i, p.2 i = false → z p i = 0)
    (hs : ∀ p i j, π.symm j ≤ π.symm i →
       x (both i p) j + z (both i p) j = x p j + z p j) :
    (1-q) * (∑ p, prob q p * cap z Finset.univ p) ≤ ∑ p, prob q p * cap x Finset.univ p := by
  let a := fun p i => x p i + z p i
  have le (s : Finset (Fin n)) (p : Toss n) : (∑ j ∈ s, x p j) ≤ ∑ j ∈ s, a p j :=
    Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hz p j)
  have aux (s : Finset (Fin n)) :
      (1-q) * (∑ p, prob q p * cap a s p) ≤ ∑ p, prob q p * cap x s p := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hn : s.Nonempty
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s π.symm hn
        let r := s.erase i
        let D := fun f p => cap f s p - cap f r p
        have hD (p : Toss n) : D a (both i p) = D a p := by
          unfold D cap
          rw [Finset.sum_congr rfl (show ∀ j ∈ s, a (both i p) j = a p j from
              fun j hj => hs p i j (hmax j hj)),
            Finset.sum_congr rfl (show ∀ j ∈ r, a (both i p) j = a p j from
              fun j hj => hs p i j (hmax j (Finset.mem_of_mem_erase hj)))]
        have hxD (p : Toss n) (h : p.2 i = false) : D a p ≤ D x p := by
          have he : a p i = x p i := by simp [a, hf p i h]
          have hp := hx p i
          have hl := le r p
          unfold D cap
          rw [← Finset.sum_erase_add s (a p) hi, ← Finset.sum_erase_add s (x p) hi, he]
          change min 1 ((∑ j ∈ r, a p j) + x p i) - _ ≤ min 1 ((∑ j ∈ r, x p j) + x p i) - _
          simp only [min_def]
          split_ifs <;> linarith
        have zero (p : Toss n) (h : p.2 i = true) : D x p = 0 := by
          unfold D cap
          rw [← Finset.sum_erase_add s (x p) hi, ht p i h, add_zero, sub_self]
        let L := fun p => (1-q) * (prob q p * D a p)
        let U := fun p => prob q p * D x p
        have localBound (p : Toss n) (h : p.2 i = false) :
            L p + L (both i p) ≤ U p + U (both i p) := by
          unfold L U
          rw [hD p, zero (both i p) (by simp [both, h]), mul_zero, add_zero,
            ← mul_add, ← add_mul, ← mul_assoc, portion _ _ _ h]
          exact mul_le_mul_of_nonneg_left (hxD p h) (probNN hq p)
        have pairs : (∑ p, (L p + L (flipBoth i p))) ≤ ∑ p, (U p + U (flipBoth i p)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          cases h : p.2 i with
          | false => exact localBound p h
          | true =>
            have lb := localBound (both i p) (by simp [both, h])
            rw [twice, add_comm, add_comm (U _)] at lb
            exact lb
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp (flipBoth i) L,
          Equiv.sum_comp (flipBoth i) U] at pairs
        have diff : ∑ p, L p ≤ ∑ p, U p := by linarith only [pairs]
        unfold L U D at diff
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum] at diff
        have hprev := ih r (Finset.erase_ssubset hi)
        linarith only [hprev, diff]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        simp [cap]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sub_nonneg.mpr hq.2)) (aux Finset.univ)
  intro p _
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl
    (Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (hx p i))) (probNN hq p)

private noncomputable def density {n m : ℕ} (b : Fin n → Buyer m) (x : Fin n → Vec m)
    (j : Fin m) (w : ℝ) (i : Fin n) : ℝ :=
  x i j * (if w ≤ (b i).q (x i) j then 1 else 0)

private lemma fdNN {A : Regime} {n m : ℕ} {b : Fin n → Buyer m} {x : Fin n → Vec m}
    (hb : ∀ i, (b i).Valid A) (hx : ∀ i, InDom A (x i)) : 0 ≤ FD A b x := by
  rw [fdCake b x (fun i j => ((hb i).2 _ (hx i)).1 j) hx]
  exact Finset.sum_nonneg fun j _ => integral_nonneg fun w => le_min zero_le_one
    (Finset.sum_nonneg fun i _ => mul_nonneg (dom01 (hx i j)).1 (by split <;> norm_num))

private lemma fdAvg {A : Regime} {n m : ℕ} (b : Toss n → Fin n → Buyer m) (x : Toss n → Fin n → Vec m)
    (hb : ∀ p i, (b p i).Valid A) (hx : ∀ p i, InDom A (x p i)) (q : ℝ) :
    let L := fun j w => ∑ p, prob q p * min 1 (∑ i, density (b p) (x p) j w i)
    (∑ p, prob q p * FD A (b p) (x p)) = (∑ j, ∫ w in Set.Ioi (0:ℝ), L j w) ∧
    ∀ j, IntegrableOn (L j) (Set.Ioi (0:ℝ)) := by
  intro L
  have hi (j : Fin m) (p : Toss n) (_ : p ∈ Finset.univ) :
      IntegrableOn (fun w => prob q p * min 1 (∑ i, density (b p) (x p) j w i)) (Set.Ioi (0:ℝ)) :=
    ((best _ _ (fun i => ((hb p i).2 _ (hx p i)).1 j) (fun i => hx p i j) 1 (oneDom A)).1).const_mul _
  refine ⟨?_, fun j => integrable_finsetSum _ (hi j)⟩
  have eq (p : Toss n) := fdCake (b p) (x p) (fun i j => ((hb p i).2 _ (hx p i)).1 j) (hx p)
  simp_rw [eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold L
  rw [integral_finsetSum _ (hi j)]
  exact Finset.sum_congr rfl fun p _ => (integral_const_mul _ _).symm

private lemma roleAvg {n : ℕ} {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (f : Toss n → ℝ)
    (hn : ∀ p, 0 ≤ f p) :
    ENNReal.ofReal (∑ p, prob q p * f p) =
      ∑ c : Fin n → Bool, bernExp q (fun H => ENNReal.ofReal (f (c,H))) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => mul_nonneg (probNN hq p) (hn p)),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun H _ =>
    ENNReal.ofReal_mul (probNN hq (c,H))

private lemma weightedFD {A : Regime} {n m : ℕ} (π : Equiv.Perm (Fin n))
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (b d : Toss n → Fin n → Buyer m) (x z : Toss n → Fin n → Vec m)
    (hb : ∀ p i, (b p i).Valid A) (hd : ∀ p i, (d p i).Valid A)
    (hx : ∀ p i, InDom A (x p i)) (hz : ∀ p i, InDom A (z p i))
    (ht : ∀ p i, p.2 i = true → b p i = Buyer.zero m)
    (hf : ∀ p i, p.2 i = false → d p i = Buyer.zero m)
    (hs : ∀ j w, 0 < w → ∀ p i k, π.symm k ≤ π.symm i →
      let a := fun r => density (b r) (x r) j w k + density (d r) (z r) j w k
      a (both i p) = a p) :
    ENNReal.ofReal (1-q) * (∑ c : Fin n → Bool, bernExp q (fun H =>
      ENNReal.ofReal (FD A (d (c,H)) (z (c,H))))) ≤
      ∑ c : Fin n → Bool, bernExp q (fun H => ENNReal.ofReal (FD A (b (c,H)) (x (c,H)))) := by
  rw [← roleAvg hq (fun p => FD A (d p) (z p)) (fun p => fdNN (hd p) (hz p)),
    ← roleAvg hq (fun p => FD A (b p) (x p)) (fun p => fdNN (hb p) (hx p)),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hq.2)]
  apply ENNReal.ofReal_le_ofReal
  have h1 := fdAvg d z hd hz q
  have h2 := fdAvg b x hb hx q
  rw [h1.1, h2.1, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((h1.2 j).const_mul _) (h2.2 j) measurableSet_Ioi fun w hw => ?_
  have hneg : ¬ w ≤ 0 := not_le.mpr hw
  refine cappedSplit π hq (fun p => density (b p) (x p) j w) (fun p => density (d p) (z p) j w)
    (fun p i => mul_nonneg (dom01 (hx p i j)).1 (by split <;> norm_num))
    (fun p i => mul_nonneg (dom01 (hz p i j)).1 (by split <;> norm_num)) ?_ ?_ (hs j w hw)
  · intro p i hp; simp [density, ht p i hp, Buyer.zero, hneg]
  · intro p i hp; simp [density, hf p i hp, Buyer.zero, hneg]

private noncomputable def sc {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) :=
  roleSc p.2 (fun i => (gogPair (V i) (p.1 i)).1)

private noncomputable def rr {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) :=
  roleR p.2 (fun i => (gogPair (V i) (p.1 i)).2)

private lemma earlier {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) {i j : Fin n} (h : j ≠ i) :
    sc V (both i p) j = sc V p j ∧ rr V (both i p) j = rr V p j := by
  simp [sc, rr, roleSc, roleR, both, h]

private lemma switchRoles {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (p : Toss n) (i : Fin n) :
    sc V (both i p) i = rr V p i ∧ rr V (both i p) i = sc V p i := by
  simp only [sc, rr, roleSc, roleR, both, Function.update_self, gogPair]
  cases p.1 i <;> cases p.2 i <;> simp

private lemma sameState {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (ω : F.Ω) (π : Equiv.Perm (Fin n)) (p : Toss n) (i k : Fin n) (h : π.symm k ≤ π.symm i) :
    savedState F ω π (sc V (both i p)) k = savedState F ω π (sc V p) k := by
  have aux (t : ℕ) (ht : t ≤ (π.symm i).val) :
      fdState F ω π (sc V (both i p)) t = fdState F ω π (sc V p) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t < n := Nat.lt_trans ht (π.symm i).isLt
      have ne : π ⟨t, lt⟩ ≠ i := by
        intro hi
        have h' := congrArg π.symm hi
        rw [Equiv.symm_apply_apply] at h'
        exact (Nat.ne_of_lt ht) (congrArg Fin.val h')
      rw [fdState, fdState, dif_pos lt, dif_pos lt, ih (Nat.le_of_succ_le ht), (earlier V p ne).1]
  exact aux _ h

private lemma validRoles {A : Regime} {n m : ℕ} {V : Fin n → Fin 2 → Buyer m}
    (hv : ∀ i t, (V i t).Valid A) (p : Toss n) (i : Fin n) :
    (sc V p i).Valid A ∧ (rr V p i).Valid A := by
  have hz : (Buyer.zero m).Valid A := by
    simp [Buyer.zero, Buyer.Valid, IsValuation, IsSupporting, dot]
  simp only [sc, rr, roleSc, roleR, gogPair]
  cases p.1 i <;> cases p.2 i <;> simp [hv, hz]

private lemma oneOrder {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (hv : ∀ i t, (V i t).Valid A) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (ω : F.Ω)
    (π : Equiv.Perm (Fin n)) :
    ENNReal.ofReal (1-q) * (∑ c : Fin n → Bool, bernExp q (fun H =>
      ENNReal.ofReal (FD A (sc V (c,H)) (replayZ F H π ω (fun i => (gogPair (V i) (c i)).1))))) ≤
      ∑ c : Fin n → Bool, bernExp q (fun H => ENNReal.ofReal (FD A (rr V (c,H))
        (replayX F H π ω (fun i => (gogPair (V i) (c i)).1) (fun i => (gogPair (V i) (c i)).2)))) := by
  let out := fun (v : Toss n → Fin n → Buyer m) p i =>
    (F.step (savedState F ω π (sc V p) i) i (v p i)).1
  refine weightedFD π hq (rr V) (sc V) (fun p i => (out (rr V) p i).1)
    (fun p i => (out (sc V) p i).1) (fun p i => (validRoles hv p i).2)
    (fun p i => (validRoles hv p i).1) (fun p i => (out (rr V) p i).2)
    (fun p i => (out (sc V) p i).2) ?_ ?_ ?_
  · intro p i h; simp [rr, roleR, h]
  · intro p i h; simp [sc, roleSc, h]
  · intro j w _ p i k h
    simp only [density, out, sameState F V ω π p i k h]
    by_cases he : k=i
    · subst k; rw [(switchRoles V p i).1, (switchRoles V p i).2, add_comm]
    · rw [(earlier V p he).1, (earlier V p he).2]

private lemma reorder {n : ℕ} (q : ℝ)
    (f : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n) → ℝ≥0∞) :
    avg (fun c => bernExp q (fun H => avg (f c H))) =
      (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ * (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)⁻¹ *
      ∑ π, ∑ c, bernExp q (fun H => f c H π) := by
  unfold avg bernExp
  rw [Finset.sum_comm (f := fun π c => ∑ H, ENNReal.ofReal (∏ i, bernW q (H i)) * f c H π),
    mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm (f := fun π H => ENNReal.ofReal (∏ i, bernW q (H i)) * f c H π),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by rw [← Finset.mul_sum, mul_left_comm]

private abbrev Bits (n : ℕ) := Fin n → Bool
private abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

private noncomputable def sample {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c : Bits n) :=
  fun i => (gogPair (V i) (c i)).1

private noncomputable def realP {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c : Bits n) :=
  fun i => (gogPair (V i) (c i)).2

private noncomputable def mixAvg {n : ℕ} (q : ℝ) (f : Bits n → Bits n → Order n → ℝ≥0∞) :=
  avg fun c => bernExp q fun H => avg (f c H)

private lemma mixLe {n : ℕ} (q : ℝ) {f g : Bits n → Bits n → Order n → ℝ≥0∞}
    (h : ∀ c H π, f c H π ≤ g c H π) : mixAvg q f ≤ mixAvg q g :=
  avgLe fun c => Finset.sum_le_sum fun H _ => mul_le_mul_right (avgLe (h c H)) _

private lemma mixMul {n : ℕ} (q : ℝ) (a : ℝ≥0∞) (f : Bits n → Bits n → Order n → ℝ≥0∞) :
    a * mixAvg q f = mixAvg q (fun c H π => a * f c H π) := by
  unfold mixAvg
  rw [avgMul]
  congr 1
  funext c
  unfold bernExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by rw [mul_left_comm, avgMul a]

private lemma piBern {Ω : Type} (p : RandomSource Ω) {n m : ℕ} (q : ℝ)
    (f : Bits n → (Fin m → Ω) → ℝ≥0∞) :
    bernExp q (fun H => pexpPi p (f H)) ≤ pexpPi p (fun w => bernExp q (fun H => f H w)) := by
  unfold bernExp
  refine (Finset.sum_le_sum fun H _ => piMul p (ENNReal.ofReal (∏ i, bernW q (H i))) (f H)).trans ?_
  exact piSum p Finset.univ (fun H w => ENNReal.ofReal (∏ i, bernW q (H i)) * f H w)

private lemma mixPi {Ω : Type} (p : RandomSource Ω) {n m : ℕ} (q : ℝ)
    (f : Bits n → Bits n → Order n → (Fin m → Ω) → ℝ≥0∞) :
    mixAvg q (fun c H π => pexpPi p (f c H π)) ≤ pexpPi p (fun w => mixAvg q (fun c H π => f c H π w)) := by
  refine le_trans ?_ (piAvg p (fun c w => bernExp q (fun H => avg (fun π => f c H π w))))
  apply avgLe
  intro c
  refine le_trans ?_ (piBern p q (fun H w => avg (fun π => f c H π w)))
  exact Finset.sum_le_sum fun H _ => mul_le_mul_right (piAvg p (f c H)) _

private def rotate {n : ℕ} (H : Bits n) (τ : PermArray n 2) (c : Bits n) : Bits n :=
  fun i => if H i ∨ τ i 0 = 0 then c i else !(c i)

private lemma rotateTwice {n : ℕ} (H : Bits n) (τ : PermArray n 2) (c : Bits n) :
    rotate H τ (rotate H τ c) = c := by
  funext i
  unfold rotate; split <;> simp

private def rotatePerm {n : ℕ} (H : Bits n) (τ : PermArray n 2) : Equiv.Perm (Bits n) :=
  ⟨rotate H τ, rotate H τ, rotateTwice H τ, rotateTwice H τ⟩

private lemma mixRotate {n : ℕ} (q : ℝ) (f : Bits n → Bits n → Order n → ℝ≥0∞) :
    mixAvg q f = mixAvg q (fun c H π => avg (fun τ => f (rotate H τ c) H π)) := by
  have rearr (g : Bits n → Bits n → Order n → ℝ≥0∞) : mixAvg q g =
      bernExp q (fun H => avg (fun π => avg (fun c => g c H π))) := by
    unfold mixAvg bernExp
    rw [avgSum (fun c H => ENNReal.ofReal (∏ i, bernW q (H i)) * avg (g c H))]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← avgMul, avgSwap (fun c π => g c H π)]
  rw [rearr, rearr]
  exact Finset.sum_congr rfl fun H _ => congrArg (fun z => ENNReal.ofReal (∏ i, bernW q (H i)) * z)
    (congrArg avg (funext fun π => avgInvar (fun c => f c H π) (rotatePerm H)))

private noncomputable def pairInput {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) :=
  fun i (j : Fin 2) => if H i then Buyer.zero m else if j = 0 then sample V c i else realP V c i

private lemma rotSc {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) (τ : PermArray n 2) :
    roleSc H (sample V (rotate H τ c)) = roleSc H (sample V c) := by
  funext i; by_cases h : H i = true <;> simp [roleSc, sample, rotate, h]

private lemma rotSample {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) (τ : PermArray n 2) :
    (fun _ : Fin 1 => roleS1 H (sample V (rotate H τ c))) = gogSamples (pairInput V c H) τ := by
  funext k i
  have eq : k.castSucc = (0 : Fin 2) := by fin_cases k; rfl
  simp only [roleS1, sample, rotate, gogSamples, pairInput, eq, realP, gogPair]
  by_cases hh : H i = true <;> by_cases hc : c i = true <;>
    by_cases h : τ i 0 = 0 <;> simp [hh, hc, h]

private lemma rotReal {n m : ℕ} (V : Fin n → Fin 2 → Buyer m) (c H : Bits n) (τ : PermArray n 2) :
    roleR H (realP V (rotate H τ c)) = gogReal (pairInput V c H) τ := by
  funext i
  have he : (τ i (Fin.last 1) = 0) ↔ ¬ τ i 0 = 0 := by
    have ne := (τ i).injective.ne (show (0:Fin 2) ≠ Fin.last 1 by decide)
    exact (show ∀ a b : Fin 2, a ≠ b → (b = 0 ↔ ¬ a = 0) by decide) _ _ ne
  simp only [roleR, realP, rotate, gogReal, pairInput, sample, gogPair, he]
  by_cases hh : H i = true <;> by_cases hc : c i = true <;>
    by_cases h : τ i 0 = 0 <;> simp [hh, hc, h]

private lemma bzero {A : Regime} {m : ℕ} : (Buyer.zero m).Valid A := by
  simp [Buyer.zero, Buyer.Valid, IsValuation, IsSupporting, dot]

private lemma feasibleThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1) (hv : S.Valid)
    (H : Bits n) (π : Order n) (ω : F.Ω) (w : Fin m → S.Ω) (ρ : Order n)
    (s r : Fin n → Buyer m) (hs : ∀ i, (s i).Valid A) (hr : ∀ i, (r i).Valid A) :
    Feasible A (alg3 F S H π ω w ρ s r) := by
  have a := (feasibleOne (replay F) S hv (π, ω) w ρ (roleSc H s) (fun _ => roleS1 H s) (roleR H r)
    (fun _ i => by unfold roleS1; split; exact bzero; exact hs i)
    (fun i => by unfold roleR; split; exact bzero; exact hr i)).1
  constructor
  · intro i j
    unfold alg3
    split
    · cases A <;> simp [Regime.dom]
    · exact a.1 i j
  · intro j
    refine le_trans (Finset.sum_le_sum ?_) (a.2 j)
    intro i _
    unfold alg3
    split
    · exact (dom01 (a.1 i j)).1
    · exact le_rfl

private lemma welfareThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1)
    (H : Bits n) (π : Order n) (ω : F.Ω) (w : Fin m → S.Ω) (ρ : Order n)
    (s r : Fin n → Buyer m) (hr : ∀ i, (r i).Valid A) :
    (∑ i, (r i).v (alg3 F S H π ω w ρ s r i)) =
    ∑ i, (roleR H r i).v (alg1 (replay F) S (π,ω) w ρ (roleSc H s) (fun _ => roleS1 H s) (roleR H r) i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : H i = true <;> simp [alg3, roleR, h, (hr i).1.1, Buyer.zero]

private noncomputable def pX {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (ω : F.Ω) (c H : Bits n) (π : Order n) : ℝ≥0∞ := ENNReal.ofReal
  (FD A (roleR H (realP V c)) (proposal (replay F) (π,ω) (roleSc H (sample V c)) (roleR H (realP V c))))

private noncomputable def pZ {A : Regime} {n m : ℕ} (F : FDAlg A n m) (V : Fin n → Fin 2 → Buyer m)
    (ω : F.Ω) (c H : Bits n) (π : Order n) : ℝ≥0∞ := ENNReal.ofReal
  (FD A (roleSc H (sample V c)) (fdRun F ω π (roleSc H (sample V c))))

private noncomputable def rewardThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1)
    (V : Fin n → Fin 2 → Buyer m) (ρ : Order n) (ω : F.Ω) (w : Fin m → S.Ω)
    (c H : Bits n) (π : Order n) : ℝ≥0∞ := ENNReal.ofReal (∑ i, (realP V c i).v
      (alg3 F S H π ω w ρ (sample V c) (realP V c) i))

private lemma compThree {A : Regime} {n m : ℕ} (F : FDAlg A n m) (S : KSPI A n 1) (hv : S.Valid)
    (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, (V i t).Valid A) (ρ : Order n)
    {β : ℝ} (hc : S.Competitive β ρ) (ω : F.Ω) (q : ℝ) :
    ENNReal.ofReal β * mixAvg q (pX F V ω) ≤ pexpPi S.seed (m := m)
      (fun w => mixAvg q (rewardThree F S V ρ ω w)) := by
  have hp (c i) : (sample V c i).Valid A ∧ (realP V c i).Valid A := by
    unfold sample realP gogPair
    cases c i <;> simp [hV]
  let rew := rewardThree F S V ρ ω
  have point (c H : Bits n) (π : Order n) :
      ENNReal.ofReal β * avg (fun τ => pX F V ω (rotate H τ c) H π) ≤
      pexpPi S.seed (m := m) (fun w => avg (fun τ => rew w (rotate H τ c) H π)) := by
    have hu (i j) : (pairInput V c H i j).Valid A := by
      unfold pairInput
      split_ifs <;> first | exact bzero | exact (hp c i).1 | exact (hp c i).2
    have eq (τ) (w : Fin m → S.Ω) := welfareThree F S H π ω w ρ
      (sample V (rotate H τ c)) (realP V (rotate H τ c)) (fun i => (hp _ i).2)
    unfold pX rew rewardThree
    simp_rw [eq, rotSc, rotSample, rotReal]
    exact fixed (replay F) S hv (π,ω) ρ hc (roleSc H (sample V c)) (pairInput V c H) hu
  rw [mixRotate q (pX F V ω), mixMul]
  refine (mixLe q point).trans ?_
  refine (mixPi S.seed q (fun c H π w => avg (fun τ => rew w (rotate H τ c) H π))).trans ?_
  exact piLe _ fun w => (mixRotate q (rew w)).symm.le

private def allFlip (n : ℕ) : Equiv.Perm (Bits n) where
  toFun := fun c i => !(c i)
  invFun := fun c i => !(c i)
  left_inv := by intro c; funext; simp
  right_inv := by intro c; funext; simp

private lemma smoothPart {A : Regime} {n m : ℕ} (F : FDAlg A n m) {C : Buyer m → Prop}
    {Γ : ℝ → ℝ} (hs : F.Smooth C Γ) (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, C (V i t))
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    ENNReal.ofReal (Γ q) * optExp1 (A := A) V ≤ pexp F.seed (fun ω => mixAvg q (pZ F V ω)) := by
  have h (c i) : C (sample V c i) := by unfold sample gogPair; cases c i <;> exact hV i _
  have eq : optExp1 (A := A) V = avg (fun c => ENNReal.ofReal (Opt A (sample V c))) := by
    have he (c : Bits n) : realP V (allFlip n c) = sample V c := by
      funext i; simp [realP, sample, allFlip, gogPair]; cases c i <;> rfl
    change avg (fun c => ENNReal.ofReal (Opt A (realP V c))) = _
    unfold avg
    rw [← Equiv.sum_comp (allFlip n) (fun c => ENNReal.ofReal (Opt A (realP V c)))]
    simp_rw [he]
  rw [eq, avgMul]
  refine le_trans ?_ (pushAvg F.seed (fun c ω => bernExp q (fun H => avg (pZ F V ω c H))))
  exact avgLe fun c => hs.2.2 _ (h c) q hq

private lemma replayPart {A : Regime} {n m : ℕ} (F : FDAlg A n m)
    (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, (V i t).Valid A)
    {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) (ω : F.Ω) :
    ENNReal.ofReal (1-q) * mixAvg q (pZ F V ω) ≤ mixAvg q (pX F V ω) := by
  unfold mixAvg
  rw [reorder q (pZ F V ω), reorder q (pX F V ω), mul_left_comm]
  apply mul_le_mul_right
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ => oneOrder F V hV hq ω π

theorem solution (A : Regime) {n m : ℕ} (C : Buyer m → Prop) (hC : ∀ b, C b → b.Valid A)
    (F : FDAlg A n m) (S : KSPI A n 1) (Γ : ℝ → ℝ) (β : ℝ)
    (hF : F.Smooth C Γ) (hSv : S.Valid)
    (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∀ (H : Fin n → Bool) (π : Equiv.Perm (Fin n)) (ω : F.Ω) (ωs : Fin m → S.Ω)
        (ρ : Equiv.Perm (Fin n)) (s' r' : Fin n → Buyer m),
        (∀ i, C (s' i)) → (∀ i, C (r' i)) → Feasible A (alg3 F S H π ω ωs ρ s' r')) ∧
    ∀ ρ : Equiv.Perm (Fin n), S.Competitive β ρ →
      ∀ V : Fin n → Fin 2 → Buyer m, (∀ i t, C (V i t)) →
      ENNReal.ofReal (β * (1 - q) * Γ q) * optExp1 (A := A) V ≤ alg3Exp F S q ρ V := by
  constructor
  · intro H π ω w ρ s r hs hr
    exact feasibleThree F S hSv H π ω w ρ s r (fun i => hC _ (hs i)) (fun i => hC _ (hr i))
  intro ρ hc V hV
  have hv (i t) := hC _ (hV i t)
  rw [mul_assoc β, ENNReal.ofReal_mul hc.1.1, ENNReal.ofReal_mul (sub_nonneg.mpr hq.2),
      mul_assoc, mul_assoc (ENNReal.ofReal (1-q))]
  have hx : ENNReal.ofReal (1-q) * (ENNReal.ofReal (Γ q) * optExp1 (A := A) V) ≤
      pexp F.seed (fun ω => mixAvg q (pX F V ω)) := by
    refine (mul_le_mul_right (smoothPart F hF V hV hq) _).trans ?_
    exact (pushMul _ _ _).trans (pushLe _ (replayPart F V hv hq))
  refine (mul_le_mul_right hx _).trans ?_
  exact (pushMul _ _ _).trans (pushLe _ (fun ω => compThree F S hSv V hv ρ hc ω q))
