-- Prove2me | solution 1 for RegretMatching.Main.step_M4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:52.229679+00:00
-- url     : https://prove2.me/submissions/b31a2c2b-b013-44b1-9a5c-83c52d8828e0

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

import Theorems.hex_19.hex_96.Thm_RegretMatching_Main_step_M3
import Theorems.hex_23.hex_7d.Thm_RegretMatching_Main_piMat_stochastic_diag_pos
import Theorems.hex_ad.hex_62.Thm_RegretMatching_Main_lemma_M4

noncomputable section

open RegretMatching.Main MeasureTheory ProbabilityTheory Finset

section

private theorem rmDrift_prod_le {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) 1) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    let p := ∏ k ∈ s, f k
    let q := ∏ k ∈ s, g k
    have hp : 0 ≤ p := Finset.prod_nonneg fun k _ => (hf k).1
    have hp' : p ≤ 1 := Finset.prod_le_one (fun k _ => (hf k).1) (fun k _ => (hf k).2)
    calc
      |f i * p - g i * q| = |(f i - g i) * p + g i * (p - q)| := by congr 1 <;> ring
      _ ≤ |(f i - g i) * p| + |g i * (p - q)| := abs_add_le _ _
      _ = |f i - g i| * p + g i * |p - q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (hg i).1]
      _ ≤ |f i - g i| * 1 + 1 * |p - q| :=
        add_le_add (mul_le_mul_of_nonneg_left hp' (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hg i).2 (abs_nonneg _))
      _ ≤ |f i - g i| + ∑ k ∈ s, |f k - g k| := by
        simpa only [mul_one, one_mul] using add_le_add (le_refl |f i - g i|) ih

theorem rmDrift
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (t v : ℕ), 1 ≤ t →
      ∀ (g : Fin (t + v) → (∀ i, S i)) (x y : ∀ i, S i),
        |PhatProd u μ g x y - PhatProd u μ (fun q : Fin t => g (Fin.castAdd v q)) x y|
          ≤ D * ((v : ℝ) / t) := by
  classical
  choose C hC using (fun i : ι => step_M3 u M hM μ hμ i)
  let B (i : ι) : ℝ := |C i| / |μ|
  let K (i : ι) : ℝ := B i + ∑ _k : S i, B i
  have hB (i : ι) : 0 ≤ B i := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hsum (i : ι) : 0 ≤ ∑ _k : S i, B i := Finset.sum_nonneg fun _ _ => hB i
  refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => add_nonneg (hB i) (hsum i)), ?_⟩
  intro t v ht g x y
  by_cases hv : v = 0
  · subst v
    change |PhatProd u μ g x y - PhatProd u μ g x y| ≤ _
    simp
  let h : Fin t → (∀ i, S i) := fun q => g (Fin.castAdd v q)
  let r : ℝ := (v : ℝ) / t
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrow (i : ι) (j k : S i) :
      |PiMat u μ g i j k - PiMat u μ h i j k| ≤ K i * r := by
    let a (l : S i) := regretR u g i j l / μ
    let b (l : S i) := regretR u h i j l / μ
    have hab (l : S i) : |a l - b l| ≤ B i * r := by
      change |regretR u g i j l / μ - regretR u h i j l / μ| ≤ _
      rw [← sub_div, abs_div]
      calc
        |regretR u g i j l - regretR u h i j l| / |μ| ≤ (C i * r) / |μ| :=
          div_le_div_of_nonneg_right (hC i t v ht (by omega) g j l) (abs_nonneg μ)
        _ ≤ (|C i| * r) / |μ| := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hr) (abs_nonneg μ)
        _ = B i * r := by dsimp [B]; ring
    by_cases he : k = j
    · subst k
      simp only [PiMat, if_pos rfl]
      let s := (Finset.univ : Finset (S i)).erase j
      calc
        |(1 - ∑ l ∈ s, a l) - (1 - ∑ l ∈ s, b l)| = |∑ l ∈ s, (a l - b l)| := by
          rw [Finset.sum_sub_distrib, show (1 - ∑ l ∈ s, a l) - (1 - ∑ l ∈ s, b l) =
            -((∑ l ∈ s, a l) - ∑ l ∈ s, b l) by ring, abs_neg]
        _ ≤ ∑ l ∈ s, |a l - b l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ s, B i * r := Finset.sum_le_sum fun l _ => hab l
        _ ≤ ∑ _l : S i, B i * r :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => mul_nonneg (hB i) hr
        _ = (∑ _l : S i, B i) * r := (Finset.sum_mul ..).symm
        _ ≤ K i * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hB i)) hr
    · simpa only [PiMat, if_neg he] using
        (hab k).trans (mul_le_mul_of_nonneg_right
          (show B i ≤ K i from le_add_of_nonneg_right (hsum i)) hr)
  have hentry {n : ℕ} (hn : 1 ≤ n) (z : Fin n → (∀ i, S i)) (i : ι) :
      PiMat u μ z i (x i) (y i) ∈ Set.Icc (0 : ℝ) 1 :=
    mem_Icc_of_mem_stdSimplex ((piMat_stochastic_diag_pos u M hM μ hμ i hn z).1 (x i)) (y i)
  calc
    |PhatProd u μ g x y - PhatProd u μ h x y| ≤
        ∑ i, |PiMat u μ g i (x i) (y i) - PiMat u μ h i (x i) (y i)| :=
      rmDrift_prod_le Finset.univ _ _ (hentry (n := t + v) (by omega) g) (hentry ht h)
    _ ≤ ∑ i, K i * r := Finset.sum_le_sum fun i _ => hrow i (x i) (y i)
    _ = (∑ i, K i) * r := (Finset.sum_mul ..).symm

end

open RegretMatching.Main Finset MeasureTheory ProbabilityTheory

section

variable {B : Type}

def rmFreeze (t : ℕ) (K : (n : ℕ) → (Fin n → B) → Matrix B B ℝ)
    (κ : (n : ℕ) → (Fin n → B) → B → ℝ) (n : ℕ) (b : Fin n → B) (y : B) : ℝ :=
  if h : t ≤ n ∧ 0 < n then
    K t (fun i => b (Fin.castLE h.1 i)) (b ⟨n - 1, by omega⟩) y
  else κ n b y

theorem rmMultiStep_freeze [Fintype B] [DecidableEq B]
    (t : ℕ) (K : (n : ℕ) → (Fin n → B) → Matrix B B ℝ)
    (κ : (n : ℕ) → (Fin n → B) → B → ℝ) {n : ℕ} (b : Fin n → B)
    (ht : 0 < t) (htn : t ≤ n) (w : ℕ) (y : B) :
    multiStep (rmFreeze t K κ) n b w y =
      (K t (fun i => b (Fin.castLE htn i)) ^ (w + 1)) (b ⟨n - 1, by omega⟩) y := by
  induction w generalizing n with
  | zero =>
    simp only [multiStep, rmFreeze, dif_pos (And.intro htn (lt_of_lt_of_le ht htn)),
      Nat.zero_add, pow_one]
  | succ w ih =>
    have hs : t ≤ n + 1 := by omega
    have prefix_snoc (x : B) :
        (fun i : Fin t => (Fin.snoc b x : Fin (n+1) → B) (Fin.castLE hs i)) =
          (fun i : Fin t => b (Fin.castLE htn i)) := by
      funext i
      change (Fin.snoc b x : Fin (n+1) → B) (Fin.castLE htn i).castSucc = b (Fin.castLE htn i)
      rw [Fin.snoc_castSucc]
    have last_snoc (x : B) : (Fin.snoc b x : Fin (n+1) → B) ⟨(n + 1) - 1, by omega⟩ = x := by
      change (Fin.snoc b x : Fin (n+1) → B) (Fin.last n) = x
      rw [Fin.snoc_last]
    rw [multiStep, pow_succ' _ (w + 1), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih (n := n + 1) (b := Fin.snoc b x) (htn := hs), prefix_snoc x, last_snoc x]
    simp only [rmFreeze, dif_pos (And.intro htn (lt_of_lt_of_le ht htn))]

end

open RegretMatching.Main MeasureTheory ProbabilityTheory Finset

/-- `rmMultiStep_eq_condProb hplay h hh w x` gives the law of `play (n + w)`
conditioned on the length-`n` history `h`. The kernel at `w = 0` already
predicts `play n`. The game, probability measure, and play are inferred from `hplay`. -/
theorem rmMultiStep_eq_condProb
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {u : ι → (∀ i, S i) → ℝ} {μ : ℝ} {p₁ : ∀ i, S i → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {play : ℕ → Ω → (∀ i, S i)} (hplay : IsPlay (rmMixed u μ p₁) P play)
    {n : ℕ} (h : Fin n → (∀ i, S i)) (hh : P {ω | hist play n ω = h} ≠ 0)
    (w : ℕ) (x : ∀ i, S i) :
    multiStep (fun k b y => ∏ i, rmMixed u μ p₁ k b i (y i)) n h w x =
      condProb P play h {ω | play (n + w) ω = x} := by
  classical
  let κ (k : ℕ) (b : Fin k → (∀ i, S i)) (y : ∀ i, S i) :=
    ∏ i, rmMixed u μ p₁ k b i (y i)
  let H (k : ℕ) (b : Fin k → (∀ i, S i)) : Set Ω := {ω | hist play k ω = b}
  let E (k : ℕ) (y : ∀ i, S i) : Set Ω := {ω | play k ω = y}
  have measH (k : ℕ) (b : Fin k → (∀ i, S i)) : MeasurableSet (H k b) := by
    have heq : H k b = ⋂ j : Fin k, E j (b j) := by
      ext ω
      rw [Set.mem_iInter]
      exact ⟨fun e j => congrFun e j, fun e => funext e⟩
    rw [heq]
    exact MeasurableSet.iInter fun j => hplay.1 j (b j)
  have hsnoc (k : ℕ) (b : Fin k → (∀ i, S i)) (y : ∀ i, S i) :
      H (k + 1) (Fin.snoc b y) = H k b ∩ E k y := by
    ext ω
    change (hist play (k + 1) ω = Fin.snoc b y) ↔ (hist play k ω = b ∧ play k ω = y)
    constructor
    · intro e
      constructor
      · funext j
        simpa only [hist, Fin.val_castSucc, Fin.snoc_castSucc] using congrFun e j.castSucc
      · simpa only [hist, Fin.val_last, Fin.snoc_last] using congrFun e (Fin.last k)
    · rintro ⟨hb, hy⟩
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [hist, Fin.val_last, Fin.snoc_last] using hy
      · simpa only [hist, Fin.val_castSucc, Fin.snoc_castSucc] using congrFun hb i
  have cond_mass (k : ℕ) (b : Fin k → (∀ i, S i)) (A : Set Ω) :
      condProb P play b A * P.real (H k b) = P.real (H k b ∩ A) := by
    simpa only [condProb, measureReal_def, ENNReal.toReal_mul, H] using
      congrArg ENNReal.toReal (cond_mul_eq_inter (measH k b) A P)
  have step_mass (k : ℕ) (b : Fin k → (∀ i, S i)) (y : ∀ i, S i) :
      κ k b y * P.real (H k b) = P.real (H (k + 1) (Fin.snoc b y)) := by
    rw [hsnoc]
    by_cases hz : P (H k b) = 0
    · have hz' : P (H k b ∩ E k y) = 0 := measure_mono_null Set.inter_subset_left hz
      simp [measureReal_def, hz, hz']
    · have hk : condProb P play b (E k y) = κ k b y := hplay.2 k b hz y
      rw [← hk]
      exact cond_mass k b (E k y)
  -- Keeping the history mass in the induction includes every null extension.
  have weighted (v k : ℕ) (b : Fin k → (∀ i, S i)) :
      multiStep κ k b v x * P.real (H k b) = P.real (H k b ∩ E (k + v) x) := by
    induction v generalizing k with
    | zero => simpa only [multiStep, Nat.add_zero, hsnoc] using step_mass k b x
    | succ v ih =>
      let A := E (k + (v + 1)) x
      let D (y : ∀ i, S i) := (H k b ∩ E k y) ∩ A
      have partition : (⋃ y, D y) = H k b ∩ A := by
        ext ω
        constructor
        · intro hω
          obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hω
          exact ⟨hy.1.1, hy.2⟩
        · intro hω
          exact Set.mem_iUnion.mpr ⟨play k ω, ⟨⟨hω.1, rfl⟩, hω.2⟩⟩
      have disj (y z : ∀ i, S i) (hyz : y ≠ z) : Disjoint (D y) (D z) := by
        apply Set.disjoint_left.mpr
        intro ω hy hz
        have ey : play k ω = y := hy.1.2
        have ez : play k ω = z := hz.1.2
        exact hyz (ey.symm.trans ez)
      have measD (y : ∀ i, S i) : MeasurableSet (D y) :=
        ((measH k b).inter (hplay.1 k y)).inter (hplay.1 (k + (v + 1)) x)
      change (∑ y, κ k b y * multiStep κ (k + 1) (Fin.snoc b y) v x) *
        P.real (H k b) = P.real (H k b ∩ A)
      rw [Finset.sum_mul, ← partition, measureReal_iUnion_fintype (μ := P) (f := D)
        (fun _ _ hne => disj _ _ hne) measD]
      refine Finset.sum_congr rfl fun y _ => ?_
      calc
        _ = multiStep κ (k + 1) (Fin.snoc b y) v x * (κ k b y * P.real (H k b)) := by ring
        _ = multiStep κ (k + 1) (Fin.snoc b y) v x * P.real (H (k + 1) (Fin.snoc b y)) := by
          rw [step_mass]
        _ = P.real (H (k + 1) (Fin.snoc b y) ∩ E ((k + 1) + v) x) := ih (k + 1) (Fin.snoc b y)
        _ = P.real (D y) := by
          dsimp only [D, A]
          rw [hsnoc, show (k + 1) + v = k + (v + 1) by omega]
  have hn : P.real (H n h) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top P _)).2 hh
  exact mul_right_cancel₀ hn ((weighted w n h).trans (cond_mass n h (E (n + w) x)).symm)

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ) :
    ∃ C : ℝ, ∀ (p₁ : ∀ i, S i → ℝ), (∀ i, p₁ i ∈ stdSimplex ℝ (S i)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (play : ℕ → Ω → (∀ i, S i)), IsPlay (rmMixed u μ p₁) P play →
        ∀ (t w : ℕ) (ht : 1 ≤ t), 1 ≤ w → ∀ h : Fin t → (∀ i, S i),
          P {ω | hist play t ω = h} ≠ 0 → ∀ s : (∀ i, S i),
          |condProb P play h {ω | play (t + w - 1) ω = s}
              - shatProb u μ h (h ⟨t - 1, by omega⟩) w s|
            ≤ C * ((w : ℝ) ^ 2 / t) := by
  classical
  obtain ⟨D, hD, drift⟩ := rmDrift u M hM μ hμ
  let N : ℝ := Fintype.card (∀ i, S i)
  refine ⟨N * D, ?_⟩
  intro p₁ hp Ω _ P _ play hplay t w ht hw h hh y
  cases w with
  | zero => omega
  | succ w =>
    let K (n : ℕ) (b : Fin n → (∀ i, S i)) := PhatProd u μ b
    let κ (n : ℕ) (b : Fin n → (∀ i, S i)) (z : ∀ i, S i) := ∏ i, rmMixed u μ p₁ n b i (z i)
    have Krow (n : ℕ) (hn : 1 ≤ n) (b : Fin n → (∀ i, S i)) (x : ∀ i, S i) :
        (∀ z, 0 ≤ K n b x z) ∧ ∑ z, K n b x z = 1 := by
      have rows (i : ι) := (piMat_stochastic_diag_pos u M hM μ hμ i hn b).1 (x i)
      constructor
      · exact fun z => Finset.prod_nonneg fun i _ => (rows i).1 (z i)
      · change (∑ z : ∀ i, S i, ∏ i, PiMat u μ b i (x i) (z i)) = 1
        calc
          _ = ∏ i, ∑ j, PiMat u μ b i (x i) j := by
            symm
            first | exact Fintype.prod_sum _ | exact Finset.prod_univ_sum _ | exact Finset.prod_univ_sum _ _ | exact?
          _ = 1 := Finset.prod_eq_one fun i _ => (rows i).2
    have actual (n : ℕ) (hn : 0 < n) (b : Fin n → (∀ i, S i)) (z : ∀ i, S i) :
        κ n b z = K n b (b ⟨n-1, by omega⟩) z := by
      cases n with
      | zero => omega
      | succ n => rfl
    have Xrow (n : ℕ) (hn : 1 ≤ n) (b : Fin n → (∀ i, S i)) :
        (∀ z, 0 ≤ κ n b z) ∧ ∑ z, κ n b z = 1 := by
      simpa only [actual n hn] using Krow n hn b (b ⟨n-1, by omega⟩)
    have Yrow (n : ℕ) (hn : 1 ≤ n) (b : Fin n → (∀ i, S i)) :
        (∀ z, 0 ≤ rmFreeze t K κ n b z) ∧ ∑ z, rmFreeze t K κ n b z = 1 := by
      by_cases ht' : t ≤ n ∧ 0 < n
      · simpa only [rmFreeze, dif_pos ht'] using Krow t ht (fun j => b (Fin.castLE ht'.1 j)) (b ⟨n-1, by omega⟩)
      · simpa only [rmFreeze, dif_neg ht'] using Xrow n hn b
    let β (n : ℕ) := D * (((n - t : ℕ) : ℝ) / t)
    have hd (n : ℕ) (hn : 1 ≤ n) (b : Fin n → (∀ i, S i)) (z : ∀ i, S i) :
        |κ n b z - rmFreeze t K κ n b z| ≤ β n := by
      by_cases htn : t ≤ n
      · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le htn
        rw [rmFreeze, dif_pos ⟨htn, hn⟩, actual _ hn]
        simpa only [β, K, Fin.castAdd, Fin.castLE, Nat.add_sub_cancel_left] using drift t v ht b (b ⟨t+v-1, by omega⟩) z
      · rw [rmFreeze, dif_neg (by simp [htn]), sub_self, abs_zero]
        dsimp [β]
        positivity
    have bound := lemma_M4 κ (rmFreeze t K κ) (fun n hn b => (Xrow n hn b).1)
      (fun n hn b => (Xrow n hn b).2) (fun n hn b => (Yrow n hn b).1)
      (fun n hn b => (Yrow n hn b).2) β hd t ht w h y
    have hact := rmMultiStep_eq_condProb hplay h hh w y
    have hf := rmMultiStep_freeze t K κ h ht (le_refl t) w y
    change multiStep κ t h w y = _ at hact
    change multiStep (rmFreeze t K κ) t h w y = shatProb u μ h (h ⟨t-1, by omega⟩) (w+1) y at hf
    rw [hact, hf] at bound
    rw [show t + (w+1) - 1 = t+w by omega]
    apply bound.trans
    have hs : (∑ r ∈ Finset.range (w+1), β (t+r)) ≤ ∑ _r ∈ Finset.range (w+1), D * (((w+1 : ℕ) : ℝ) / t) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' : r ≤ w+1 := le_of_lt (Finset.mem_range.mp hr)
      simp only [β, Nat.add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hr') (Nat.cast_nonneg t)) hD
    calc
      _ ≤ N * ∑ _r ∈ Finset.range (w+1), D * (((w+1 : ℕ) : ℝ) / t) :=
        mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
