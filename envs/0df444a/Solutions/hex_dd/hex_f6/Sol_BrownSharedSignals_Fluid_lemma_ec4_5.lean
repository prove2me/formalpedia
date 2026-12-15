-- Prove2me | solution 1 for BrownSharedSignals.Fluid.lemma_ec4_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:21:01.875188+00:00
-- url     : https://prove2.me/submissions/36443117-267b-4db8-90d2-fdca41d4ece1

import Definitions.hex_90.hex_86.Def_BrownSharedSignals_Fluid_GreedyPolicy

open scoped BigOperators
open BrownSharedSignals.Fluid

theorem g_notmem {N : ℕ} (c a : Fin N → ℝ) :
    ∀ (L : List (Fin N)) (acc : ℝ × (Fin N → ℝ)) (i : Fin N), i ∉ L →
    (L.foldl (fun (acc : ℝ × (Fin N → ℝ)) i =>
      if c i ≤ acc.1 then (acc.1 - c i, Function.update acc.2 i (a i)) else acc) acc).2 i = acc.2 i := by
  intro L
  induction L with
  | nil => intros; rfl
  | cons j L ih =>
    intro acc i hi
    simp only [List.mem_cons, not_or] at hi
    rw [List.foldl_cons, ih _ _ hi.2]
    split_ifs
    · simp [Function.update, hi.1]
    · rfl

theorem g_main {N : ℕ} (c a : Fin N → ℝ) (blo : ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hz : ∀ i, a i = 0 → c i = 0) (hb : ∀ i, a i ≠ 0 → blo ≤ c i) :
    ∀ (L : List (Fin N)), L.Nodup → ∀ (r0 : ℝ) (x0 : Fin N → ℝ), 0 ≤ r0 → (∀ i ∈ L, x0 i = 0) →
    let res := (L.foldl (fun (acc : ℝ × (Fin N → ℝ)) i =>
      if c i ≤ acc.1 then (acc.1 - c i, Function.update acc.2 i (a i)) else acc) (r0, x0)).2
    (L.map (fun i => if res i = a i then (0:ℝ) else 1)).sum = 0 ∨
      blo * ((L.map (fun i => if res i = a i then (0:ℝ) else 1)).sum - 1) < (L.map c).sum - r0 := by
  intro L
  induction L with
  | nil => intros; simp
  | cons j L ih =>
    intro hnd r0 x0 hr0 hx0
    simp only [List.nodup_cons] at hnd
    have hsumL : 0 ≤ (L.map c).sum := List.sum_nonneg (by simpa using fun i _ => hc0 i)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hj : c j ≤ r0
    · rw [if_pos hj]
      have := ih hnd.2 (r0 - c j) (Function.update x0 j (a j)) (by linarith)
        (by intro i hi; have : i ≠ j := fun h => hnd.1 (h ▸ hi); simp [this, hx0 i (List.mem_cons_of_mem _ hi)])
      simp only at this
      rw [g_notmem c a L _ j hnd.1]
      simp only [Function.update_self, if_true, zero_add]
      rcases this with h | h
      · left; exact h
      · right; linarith
    · rw [if_neg hj]
      have := ih hnd.2 r0 x0 hr0 (fun i hi => hx0 i (List.mem_cons_of_mem _ hi))
      simp only at this
      rw [g_notmem c a L _ j hnd.1]
      have hx0j : x0 j = 0 := hx0 j (List.mem_cons_self)
      have haj : a j ≠ 0 := by
        intro h0; exact hj (by rw [hz j h0]; exact hr0)
      have hne : ¬ (x0 j = a j) := by rw [hx0j]; exact fun h => haj h.symm
      simp only [hne, if_false]
      right
      have hbj := hb j haj
      push Not at hj
      rcases this with h | h
      · rw [h]; nlinarith
      · nlinarith

theorem g_repair {N T : ℕ} (M : Model N T) (v : Priority M) (t : ℕ) (s : State M) (z : Signal M)
    (a : Fin N → ℝ) (blo : ℝ) (hblo : 0 < blo)
    (hc0 : ∀ i, 0 ≤ M.consumption t i (s i) z (a i))
    (hz : ∀ i, a i = 0 → M.consumption t i (s i) z (a i) = 0)
    (hb : ∀ i, a i ≠ 0 → blo ≤ M.consumption t i (s i) z (a i)) :
    mismatch (repair M v t s z a) a ≤
      1 + max 0 (∑ i, M.consumption t i (s i) z (a i) - M.budget t z) / blo := by
  classical
  set c : Fin N → ℝ := fun i => M.consumption t i (s i) z (a i) with hcdef
  set L := priorityOrder M v t s z a with hL
  have hperm : L.Perm (Finset.univ.toList) := by
    rw [hL]; unfold priorityOrder; exact List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have key := g_main c a blo hc0 hz hb L hnd (M.budget t z) (fun _ => 0) (M.budget_nonneg t z)
    (fun _ _ => rfl)
  simp only at key
  have hrep : repair M v t s z a = (L.foldl (fun (acc : ℝ × (Fin N → ℝ)) i =>
      if c i ≤ acc.1 then (acc.1 - c i, Function.update acc.2 i (a i)) else acc)
      (M.budget t z, fun _ => 0)).2 := by
    unfold repair; rfl
  have hmis : mismatch (repair M v t s z a) a =
      (L.map (fun i => if repair M v t s z a i = a i then (0:ℝ) else 1)).sum := by
    unfold mismatch
    rw [(hperm.map _).sum_eq, ← Finset.sum_map_toList]
  have hsum : (L.map c).sum = ∑ i, M.consumption t i (s i) z (a i) := by
    rw [(hperm.map _).sum_eq, Finset.sum_map_toList]
  rw [hmis]
  rw [← hrep] at key
  rw [hsum] at key
  have hm0 : 0 ≤ max 0 (∑ i, M.consumption t i (s i) z (a i) - M.budget t z) / blo :=
    div_nonneg (le_max_left _ _) hblo.le
  rcases key with h | h
  · rw [h]; linarith
  · have : (L.map (fun i => if repair M v t s z a i = a i then (0:ℝ) else 1)).sum - 1 ≤
        max 0 (∑ i, M.consumption t i (s i) z (a i) - M.budget t z) / blo := by
      rw [le_div_iff₀ hblo]
      nlinarith [le_max_right 0 (∑ i, M.consumption t i (s i) z (a i) - M.budget t z)]
    linarith


theorem e_prodphi {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] (m φ : ∀ i, β i → ℝ) :
    ∑ x : (∀ i, β i), (∏ k, m k (x k)) * ∏ k, φ k (x k) = ∏ k, ∑ b, m k b * φ k b := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k b => m k b * φ k b)).symm

theorem e_indep2 {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] (m : ∀ i, β i → ℝ) (hm1 : ∀ i, ∑ b, m i b = 1)
    (i j : ι) (hij : i ≠ j) (g : β i → ℝ) (g' : β j → ℝ) :
    ∑ x : (∀ i, β i), (∏ k, m k (x k)) * (g (x i) * g' (x j)) =
      (∑ b, m i b * g b) * (∑ b, m j b * g' b) := by
  let φ : ∀ k, β k → ℝ := fun k b =>
    (if hk : k = i then g (hk ▸ b) else 1) * (if hk : k = j then g' (hk ▸ b) else 1)
  have h1 : ∀ x : (∀ i, β i), ∏ k, φ k (x k) = g (x i) * g' (x j) := by
    intro x
    simp only [φ, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_eq_single i (fun k _ hk => dif_neg hk) (by simp)]
      simp
    · rw [Finset.prod_eq_single j (fun k _ hk => dif_neg hk) (by simp)]
      simp
  have h2 : ∀ k, ∑ b, m k b * φ k b =
      (if k = i then ∑ b, m i b * g b else 1) * (if k = j then ∑ b, m j b * g' b else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [φ, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [φ, hki]
      · simp [φ, hki, hkj, hm1 k]
  simp_rw [← h1]
  rw [e_prodphi]
  simp_rw [h2, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem e_marg {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] (m : ∀ i, β i → ℝ) (hm1 : ∀ i, ∑ b, m i b = 1)
    (i : ι) (g : β i → ℝ) :
    ∑ x : (∀ i, β i), (∏ k, m k (x k)) * g (x i) = ∑ b, m i b * g b := by
  let φ : ∀ k, β k → ℝ := fun k b => (if hk : k = i then g (hk ▸ b) else 1)
  have h1 : ∀ x : (∀ i, β i), ∏ k, φ k (x k) = g (x i) := by
    intro x
    rw [Finset.prod_eq_single i (fun k _ hk => dif_neg hk) (by simp)]
    simp [φ]
  have h2 : ∀ k, ∑ b, m k b * φ k b = (if k = i then ∑ b, m i b * g b else 1) := by
    intro k
    by_cases hki : k = i
    · subst hki; simp [φ]
    · simp [φ, hki, hm1 k]
  simp_rw [← h1]
  rw [e_prodphi]
  simp_rw [h2, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem e_var {Q : Type} [Fintype Q] (w X : Q → ℝ) (hw1 : ∑ q, w q = 1) :
    ∑ q, w q * (X q - ∑ q, w q * X q) ^ 2 = ∑ q, w q * X q ^ 2 - (∑ q, w q * X q) ^ 2 := by
  set m := ∑ q, w q * X q with hm
  have : ∀ q, w q * (X q - m) ^ 2 = w q * X q ^ 2 - 2 * m * (w q * X q) + m ^ 2 * w q := by
    intro q; ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, ← hm]
  ring

theorem e_cs {Q : Type} [Fintype Q] (w X : Q → ℝ) (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∑ q, w q = 1) :
    (∑ q, w q * X q) ^ 2 ≤ ∑ q, w q * X q ^ 2 := by
  have := e_var w X hw1
  have h0 : 0 ≤ ∑ q, w q * (X q - ∑ q, w q * X q) ^ 2 :=
    Finset.sum_nonneg (fun q _ => mul_nonneg (hw0 q) (sq_nonneg _))
  linarith


theorem c_step {N T : ℕ} (M : Model N T) (p : LocalPolicy M) (t : ℕ) (h : History M (t+1))
    (m : (i : Fin N) → Fin (M.stateSize i + 1) → ℝ)
    (hm : ∀ s, conditionalState M (independentPolicy M p) t (Fin.init h) s = ∏ i, m i (s i)) :
    ∀ s' : State M, conditionalState M (independentPolicy M p) (t+1) h s' =
      ∏ i, ∑ x, m i x * ∑ b : Action M t i x (current M (Fin.init h)),
        p t (Fin.init h) i x b * ((M.project i).transition t x (current M (Fin.init h)) b.val) (s' i) := by
  classical
  intro s'
  simp only [conditionalState, independentPolicy]
  simp_rw [hm]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  rfl

theorem c_fp {N T : ℕ} (M : Model N T) (u : Schedule M) (p : LocalPolicy M)
    (hp : DynamicFluidPolicy M u p) (t : ℕ) (ht : t < T) (h : History M t)
    (hroot : h 0 = M.initialSignal) (i : Fin N) (x : Fin (M.stateSize i + 1))
    (b : Action M t i x (current M h)) :
    scheduleState M u t h i x * p t h i x b = u t h i x b := by
  have feas := (hp.1 t ht h hroot).1
  rcases (lt_or_eq_of_le (show 0 ≤ scheduleState M u t h i x by
      rw [← feas.2.1 i x]; exact Finset.sum_nonneg (fun a _ => feas.1 i x a))) with hpos | hzero
  · rw [hp.2 t ht h hroot i x hpos b]; field_simp
  · rw [← hzero, zero_mul]
    have hs := feas.2.1 i x
    rw [← hzero] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => feas.1 i x a)).mp hs b (Finset.mem_univ _)
    rw [this]

theorem c_A {N T : ℕ} (M : Model N T) (u : Schedule M) (p : LocalPolicy M)
    (hp : DynamicFluidPolicy M u p) : ∀ t, t < T → ∀ h : History M t, h 0 = M.initialSignal →
    (∀ i x, 0 ≤ scheduleState M u t h i x) ∧ (∀ i, ∑ x, scheduleState M u t h i x = 1) ∧
    ∀ s, conditionalState M (independentPolicy M p) t h s = ∏ i, scheduleState M u t h i (s i) := by
  classical
  intro t
  induction t with
  | zero =>
    intro _ h _
    refine ⟨?_, ?_, ?_⟩
    · intro i x; simp only [scheduleState, initialFluid]; split_ifs <;> norm_num
    · intro i; simp [scheduleState, initialFluid]
    · intro s
      simp only [conditionalState, scheduleState, initialFluid]
      by_cases hs : s = M.initialState
      · subst hs; simp
      · rw [if_neg hs]
        have : ∃ i, s i ≠ M.initialState i := by
          by_contra hc; push Not at hc; exact hs (funext hc)
        obtain ⟨i, hi⟩ := this
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | succ t ih =>
    intro ht h hroot
    have hroot' : (Fin.init h) 0 = M.initialSignal := by simpa [Fin.init] using hroot
    obtain ⟨_, hf1, hcond⟩ := ih (by omega) (Fin.init h) hroot'
    have feas := (hp.1 t (by omega) (Fin.init h) hroot').1
    have hss : ∀ i y, scheduleState M u (t+1) h i y =
        ∑ x, ∑ b, ((M.project i).transition t x (current M (Fin.init h)) b.val) y *
          u t (Fin.init h) i x b := fun i y => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro i y; rw [hss]
      exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun b _ =>
        mul_nonneg (((M.project i).transition _ _ _ _).p_nonneg _) (feas.1 i x b)))
    · intro i
      simp_rw [hss]
      rw [Finset.sum_comm]
      rw [← hf1 i]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← feas.2.1 i x, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← Finset.sum_mul]
      have := ((M.project i).transition t x (current M (Fin.init h)) b.val).p_sum
      rw [this, one_mul]
    · intro s'
      rw [c_step M p t h _ hcond s']
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [hss]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [← mul_assoc, c_fp M u p hp t (by omega) (Fin.init h) hroot' i x b]
      ring

theorem solution {N T : ℕ} (M : Model N T)
    (rlo rhi blo bhi : ℝ) (hb : Bounded M rlo rhi blo bhi)
    (u : Schedule M) (p : LocalPolicy M) (hp : DynamicFluidPolicy M u p) (v : Priority M)
    (t : ℕ) (ht : t < T) (h : History M t) (hroot : h 0 = M.initialSignal) :
    conditionalActionExpectation M (independentPolicy M p) t h
      (fun s a => mismatch
        (repair M v t s (current M h) (actionVector M a)) (actionVector M a)) ≤
      1 + Real.sqrt (bhi * M.budget t (current M h)) / blo := by
  classical
  obtain ⟨_, hblo, hbb, hbd⟩ := hb
  obtain ⟨hf0, hf1, hcond⟩ := c_A M u p hp t ht h hroot
  have feas := (hp.1 t ht h hroot).1
  let c : (i : Fin N) → (x : Fin (M.stateSize i + 1)) → Action M t i x (current M h) → ℝ :=
    fun i x b => M.consumption t i x (current M h) b.val
  have hc0 : ∀ i x b, 0 ≤ c i x b := by
    intro i x b
    by_cases hb0 : b.val = 0
    · simp [c, hb0, M.consumption_zero]
    · exact le_trans hblo.le ((hbd t ht i x _ b).2 hb0).1
  have hcb : ∀ i x b, c i x b ≤ bhi := by
    intro i x b
    by_cases hb0 : b.val = 0
    · simp only [c, hb0, M.consumption_zero]; linarith
    · exact ((hbd t ht i x _ b).2 hb0).2
  set B := M.budget t (current M h) with hB
  have hpt : ∀ s (a : Actions M t s (current M h)),
      mismatch (repair M v t s (current M h) (actionVector M a)) (actionVector M a) ≤
        1 + max 0 (∑ i, c i (s i) (a i) - B) / blo := by
    intro s a
    apply g_repair M v t s (current M h) (actionVector M a) blo hblo
    · intro i; exact hc0 i (s i) (a i)
    · intro i h0; simp [actionVector, h0, M.consumption_zero]
    · intro i h0; exact ((hbd t ht i (s i) _ (a i)).2 h0).1
  -- sigma form
  let Q := Σ s : State M, Actions M t s (current M h)
  let w : Q → ℝ := fun q => conditionalState M (independentPolicy M p) t h q.1 *
    independentPolicy M p t h q.1 q.2
  have hsig : ∀ G : (s : State M) → Actions M t s (current M h) → ℝ,
      conditionalActionExpectation M (independentPolicy M p) t h G = ∑ q : Q, w q * G q.1 q.2 := by
    intro G
    unfold conditionalActionExpectation
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by simp only [w]; ring)
  have hrho1 : ∀ s : State M, ∑ a : Actions M t s (current M h), independentPolicy M p t h s a = 1 := by
    intro s
    unfold independentPolicy
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => (p t h i (s i)).p_sum)
  have hw0 : ∀ q, 0 ≤ w q := by
    intro q
    simp only [w, hcond, independentPolicy]
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => hf0 i _))
      (Finset.prod_nonneg (fun i _ => (p t h i _).p_nonneg _))
  have hw1 : ∑ q, w q = 1 := by
    have := hsig (fun _ _ => 1)
    simp only [mul_one] at this
    rw [← this]
    unfold conditionalActionExpectation
    simp only [mul_one, hrho1, hcond]
    rw [← Fintype.prod_sum]
    simp [hf1]
  -- nested evaluation helpers
  let E : (i : Fin N) → Fin (M.stateSize i + 1) → ℝ := fun i x =>
    ∑ b : Action M t i x (current M h), p t h i x b * c i x b
  let e : Fin N → ℝ := fun i => ∑ q : Q, w q * c i (q.1 i) (q.2 i)
  have he : ∀ i, e i = ∑ x, scheduleState M u t h i x * E i x := by
    intro i
    simp only [e]
    rw [← hsig (fun s a => c i (s i) (a i))]
    unfold conditionalActionExpectation
    simp only [hcond, independentPolicy]
    have : ∀ s : State M, (∑ a : Actions M t s (current M h),
        (∏ k, p t h k (s k) (a k)) * c i (s i) (a i)) = E i (s i) := by
      intro s
      exact e_marg (β := fun k => Action M t k (s k) (current M h))
        (fun k b => p t h k (s k) b) (fun k => (p t h k (s k)).p_sum) i _
    simp_rw [this]
    exact e_marg (fun k x => scheduleState M u t h k x) hf1 i (E i)
  have hind : ∀ i j, i ≠ j → ∑ q : Q, w q * (c i (q.1 i) (q.2 i) * c j (q.1 j) (q.2 j)) = e i * e j := by
    intro i j hij
    rw [he, he]
    rw [← hsig (fun s a => c i (s i) (a i) * c j (s j) (a j))]
    unfold conditionalActionExpectation
    simp only [hcond, independentPolicy]
    have : ∀ s : State M, (∑ a : Actions M t s (current M h),
        (∏ k, p t h k (s k) (a k)) * (c i (s i) (a i) * c j (s j) (a j))) = E i (s i) * E j (s j) := by
      intro s
      exact e_indep2 (β := fun k => Action M t k (s k) (current M h))
        (fun k b => p t h k (s k) b) (fun k => (p t h k (s k)).p_sum) i j hij _ _
    simp_rw [this]
    exact e_indep2 (fun k x => scheduleState M u t h k x) hf1 i j hij (E i) (E j)
  have he0 : ∀ i, 0 ≤ e i := fun i => Finset.sum_nonneg (fun q _ => mul_nonneg (hw0 q) (hc0 _ _ _))
  have hsq : ∀ i, ∑ q : Q, w q * (c i (q.1 i) (q.2 i) * c i (q.1 i) (q.2 i)) ≤ bhi * e i := by
    intro i
    simp only [e]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun q _ => ?_)
    have h1 := hc0 i (q.1 i) (q.2 i); have h2 := hcb i (q.1 i) (q.2 i)
    have := hw0 q
    have : c i (q.1 i) (q.2 i) * c i (q.1 i) (q.2 i) ≤ bhi * c i (q.1 i) (q.2 i) :=
      mul_le_mul_of_nonneg_right h2 h1
    nlinarith
  let C : Q → ℝ := fun q => ∑ i, c i (q.1 i) (q.2 i)
  set μ := ∑ q, w q * C q with hμ
  have hμe : μ = ∑ i, e i := by
    simp only [hμ, C, e, Finset.mul_sum]; exact Finset.sum_comm
  have hμB : μ ≤ B := by
    rw [hμe]
    refine le_trans (le_of_eq ?_) feas.2.2
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [he i]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [E, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← mul_assoc, c_fp M u p hp t ht h hroot i x b]
    simp only [c]; ring
  have hμ0 : 0 ≤ μ := by rw [hμe]; exact Finset.sum_nonneg (fun i _ => he0 i)
  have hC2 : ∑ q, w q * C q ^ 2 ≤ μ ^ 2 + bhi * μ := by
    have hexp : ∑ q, w q * C q ^ 2 =
        ∑ i, ∑ j, ∑ q : Q, w q * (c i (q.1 i) (q.2 i) * c j (q.1 j) (q.2 j)) := by
      have : ∀ q : Q, w q * C q ^ 2 =
          ∑ i, ∑ j, w q * (c i (q.1 i) (q.2 i) * c j (q.1 j) (q.2 j)) := by
        intro q
        simp only [C, sq]
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun q _ => this q), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [hexp]
    have hle : ∀ i j, ∑ q : Q, w q * (c i (q.1 i) (q.2 i) * c j (q.1 j) (q.2 j)) ≤
        e i * e j + (if i = j then bhi * e i else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [if_true]; nlinarith [hsq i, sq_nonneg (e i)]
      · rw [hind i j hij, if_neg hij]; linarith
    refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hle i j))) ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_mul_sum, ← hμe, ← Finset.mul_sum, ← hμe]
    ring_nf; rfl
  let Y : Q → ℝ := fun q => max 0 (C q - B)
  have hY0 : ∀ q, 0 ≤ Y q := fun q => le_max_left _ _
  have hYC : ∀ q, Y q ^ 2 ≤ (C q - μ) ^ 2 := by
    intro q
    by_cases hq : C q ≤ B
    · simp only [Y, max_eq_left (by linarith : C q - B ≤ 0)]; nlinarith [sq_nonneg (C q - μ)]
    · push Not at hq
      simp only [Y, max_eq_right (by linarith : 0 ≤ C q - B)]
      have : 0 ≤ C q - B := by linarith
      nlinarith
  have hvar := e_var w C hw1
  rw [← hμ] at hvar
  have hEY2 : ∑ q, w q * Y q ^ 2 ≤ bhi * B := by
    calc ∑ q, w q * Y q ^ 2 ≤ ∑ q, w q * (C q - μ) ^ 2 :=
          Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hYC q) (hw0 q))
      _ = ∑ q, w q * C q ^ 2 - μ ^ 2 := hvar
      _ ≤ bhi * μ := by linarith
      _ ≤ bhi * B := mul_le_mul_of_nonneg_left hμB (by linarith)
  have hEY : ∑ q, w q * Y q ≤ Real.sqrt (bhi * B) := by
    have hcs := e_cs w Y hw0 hw1
    have := Real.abs_le_sqrt (le_trans hcs hEY2)
    exact le_trans (le_abs_self _) this
  rw [hsig]
  calc ∑ q : Q, w q * mismatch (repair M v t q.1 (current M h) (actionVector M q.2)) (actionVector M q.2)
      ≤ ∑ q : Q, w q * (1 + Y q / blo) :=
        Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hpt q.1 q.2) (hw0 q))
    _ = 1 + (∑ q, w q * Y q) / blo := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hw1, Finset.sum_div, mul_div_assoc]
    _ ≤ 1 + Real.sqrt (bhi * B) / blo := by
        have := div_le_div_of_nonneg_right hEY hblo.le
        linarith
