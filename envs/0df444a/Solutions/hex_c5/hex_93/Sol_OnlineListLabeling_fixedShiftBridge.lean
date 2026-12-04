-- Prove2me | solution 1 for OnlineListLabeling.fixedShiftBridge
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T00:58:35.849571+00:00
-- url     : https://prove2.me/submissions/b7f7d983-8f16-4c73-b1c2-f9e9dcec024a

import Definitions.hex_f7.hex_96.Def_OnlineListLabeling_FixedOccupancyZeno

open OnlineListLabeling
open scoped ENNReal

private def extendPermutation {n : ℕ} (r s : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' r).trans (e.optionCongr.trans (finSuccEquiv' s).symm)

private theorem extendPermutation_at {n : ℕ} (r s : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    extendPermutation r s e r = s := by
  simp [extendPermutation]

private theorem extendPermutation_succAbove {n : ℕ} (r s : Fin (n + 1))
    (e : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPermutation r s e (r.succAbove i) = s.succAbove (e i) := by
  simp [extendPermutation]

private noncomputable def extendPermutationEquiv {n : ℕ} (r : Fin (n + 1)) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun (s, e) => extendPermutation r s e) (by
    constructor
    · rintro ⟨s, e⟩ ⟨s', e'⟩ h
      have hs : s = s' := by simpa only [extendPermutation_at] using congrArg (fun p => p r) h
      subst s'
      congr 1
      ext1 i
      have hi := congrArg (fun p => p (r.succAbove i)) h
      simp only [extendPermutation_succAbove] at hi
      exact (Fin.strictMono_succAbove s).injective hi
    · intro p
      let s := p r
      let u : Equiv.Perm (Option (Fin n)) :=
        (finSuccEquiv' r).symm.trans (p.trans (finSuccEquiv' s))
      have hu : u none = none := by simp [u, s]
      have hrestore : (Equiv.removeNone u).optionCongr = u := by
        rw [map_equiv_removeNone, hu, Equiv.swap_self]
        exact one_mul _
      refine ⟨(s, Equiv.removeNone u), ?_⟩
      change extendPermutation r s (Equiv.removeNone u) = p
      unfold extendPermutation
      rw [hrestore]
      ext i
      simp [u])

private noncomputable def priorityTableEquiv {m n : ℕ} (r : Fin (n + 1)) :
    PriorityTable m (n + 1) ≃ (Fin (Nat.log2 m + 1) → Fin (n + 1)) × PriorityTable m n :=
  (Equiv.piCongrRight (fun _ => (extendPermutationEquiv r).symm)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

private noncomputable def eraseTable {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1)) :
    PriorityTable m n := (priorityTableEquiv r t).2

private theorem erasedPriority {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1))
    (l : Fin (Nat.log2 m + 1)) (i : Fin n) :
    t l (r.succAbove i) = ((priorityTableEquiv r t).1 l).succAbove (eraseTable r t l i) := by
  let p := (extendPermutationEquiv r).symm (t l)
  have hp := congrArg (fun (e : Equiv.Perm (Fin (n + 1))) => e (r.succAbove i))
    ((extendPermutationEquiv r).apply_symm_apply (t l))
  change extendPermutation r p.1 p.2 (r.succAbove i) = t l (r.succAbove i) at hp
  rw [extendPermutation_succAbove] at hp
  exact hp.symm

private theorem uniformMapEquiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  apply PMF.ext
  intro b
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp [show ∀ a, b = e a ↔ a = e.symm b by intro a; simp [e.eq_symm_apply, eq_comm],
    Fintype.card_congr e]

private theorem uniformMapSnd {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.snd = PMF.uniformOfFintype β := by
  classical
  apply PMF.ext
  intro b
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have ha : (Fintype.card α : ℝ≥0∞) ≠ 0 := by positivity
  have hfinite : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl ha) (Or.inl hfinite), ENNReal.mul_inv_cancel_left ha hfinite]

private theorem eraseTableUniform {m n : ℕ} (r : Fin (n + 1)) :
    (PMF.uniformOfFintype (PriorityTable m (n + 1))).map (eraseTable r) =
      PMF.uniformOfFintype (PriorityTable m n) := by
  change (PMF.uniformOfFintype (PriorityTable m (n + 1))).map
    (Prod.snd ∘ priorityTableEquiv r) = _
  rw [← PMF.map_comp, uniformMapEquiv, uniformMapSnd]

private theorem erasePriorityLt {m n : ℕ} (r : Fin (n + 1)) (t : PriorityTable m (n + 1))
    {level i j : ℕ} (hl : level < Nat.log2 m + 1) (hi : i < n) (hj : j < n) :
    (PriorityTable.priority t).erase r level i < (PriorityTable.priority t).erase r level j ↔
      PriorityTable.priority (eraseTable r t) level i < PriorityTable.priority (eraseTable r t) level j := by
  simp only [Priority.erase, dif_pos hi, dif_pos hj, PriorityTable.priority, dif_pos hl,
    dif_pos (Fin.isLt (r.succAbove ⟨i, hi⟩)), dif_pos (Fin.isLt (r.succAbove ⟨j, hj⟩))]
  change (t ⟨level, hl⟩ (r.succAbove ⟨i, hi⟩)).val < (t ⟨level, hl⟩ (r.succAbove ⟨j, hj⟩)).val ↔ _
  rw [erasedPriority r t ⟨level, hl⟩ ⟨i, hi⟩, erasedPriority r t ⟨level, hl⟩ ⟨j, hj⟩]
  exact (Fin.strictMono_succAbove _).lt_iff_lt

private theorem candidateLtCount {s : Subproblem} {n j : ℕ} {ε : ℝ}
    (hj : j ∈ s.candidates n ε) : j < s.count := by
  unfold Subproblem.candidates at hj
  exact List.mem_range.mp (List.mem_filter.mp hj).1

private theorem foldPreserves {P : ℕ → Prop} (score : ℕ → ℕ) :
    ∀ (xs : List ℕ) (best : ℕ), P best → (∀ j ∈ xs, P j) →
      P (xs.foldl (fun a j => if score j < score a then j else a) best) := by
  intro xs
  induction xs with
  | nil => intro _ h _; exact h
  | cons j js ih =>
      intro best hbest hjs
      rw [List.foldl_cons]
      apply ih
      · split
        · exact hjs j (by simp)
        · exact hbest
      · exact fun i hi => hjs i (List.mem_cons_of_mem _ hi)

private theorem pivotMem (s : Subproblem) (n : ℕ) (ε : ℝ) (priority : Priority)
    (h : ¬ (s.candidates n ε).length ≤ 4) :
    let cs := s.candidates n ε
    let score := fun j => priority s.level (s.firstRank + j)
    cs.foldl (fun best j => if score j < score best then j else best) (cs.headD 0) ∈ cs := by
  dsimp only
  apply foldPreserves
  · cases hcs : s.candidates n ε with
    | nil => simp [hcs] at h
    | cons x xs => simp
  · exact fun _ hx => hx

private theorem candidatesLengthLe (s : Subproblem) (n : ℕ) (ε : ℝ) :
    (s.candidates n ε).length ≤ s.count := by
  unfold Subproblem.candidates
  simpa using List.length_filter_le _ (List.range s.count)

private theorem splitCountsFit (m n : ℕ) (ε : ℝ) (hn : 2 ≤ n)
    (hcap : (1 + ε) * (n : ℝ) ≤ m) (s : Subproblem) (j : ℕ) (hj : j ∈ s.candidates n ε) :
    j + 1 ≤ m / 2 ^ (s.level + 1) ∧ s.count - (j + 1) ≤ m / 2 ^ (s.level + 1) := by
  let D : ℝ := (n : ℝ) / 2 ^ s.level
  let α : ℝ := s.slack n ε
  let k := j + 1
  have hk : k ≤ s.count := candidateLtCount hj
  have hnpos : 0 < n := by omega
  have hD : 0 < D := by dsimp [D]; positivity
  have hlog : 1 ≤ logCost n := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ n by exact_mod_cast hn)
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  have hL : 1 ≤ Real.sqrt (logCost n) := Real.le_sqrt_of_sq_le (by simpa using hlog)
  have hLpos : 0 < Real.sqrt (logCost n) := by linarith
  unfold Subproblem.candidates at hj
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
  have hwindow : |(k : ℝ) - (s.count : ℝ) / 2| ≤ D * α / Real.sqrt (logCost n) := by
    apply abs_le.mpr
    push_cast [k]
    constructor <;> linarith only [hj.2.1, hj.2.2]
  have hα : 0 ≤ α := by
    by_contra! hneg
    have hrad := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hD hneg) hLpos
    exact (not_lt_of_ge ((abs_nonneg _).trans hwindow)) hrad
  have hradius : |(k : ℝ) - (s.count : ℝ) / 2| ≤ D * α :=
    hwindow.trans (div_le_self (mul_nonneg hD.le hα) hL)
  have hcount : (s.count : ℝ) = D * s.density n := by
    change (s.count : ℝ) = D * ((s.count : ℝ) / D)
    field_simp
  have hmargin : α = ε / 2 - |s.density n - 1| := rfl
  have hc : (s.count : ℝ) / 2 + D * α ≤ (1 + ε) * (D / 2) := by
    rw [hcount, hmargin]
    nlinarith [mul_nonneg hD.le (abs_nonneg (s.density n - 1)),
      mul_le_mul_of_nonneg_left (le_abs_self (s.density n - 1)) hD.le]
  have hfinish (b : ℕ) (hb : (b : ℝ) ≤ (1 + ε) * (D / 2)) :
      b ≤ m / 2 ^ (s.level + 1) := by
    have hden : (n : ℝ) / 2 ^ (s.level + 1) = D / 2 := by rw [pow_succ, div_div]
    rw [← hden, ← mul_div_assoc] at hb
    have hb' := (le_div_iff₀ (show 0 < (2 : ℝ) ^ (s.level + 1) by positivity)).1 hb
    exact (Nat.le_div_iff_mul_le (by positivity)).2 (by exact_mod_cast hb'.trans hcap)
  refine ⟨hfinish k ?_, hfinish (s.count - k) ?_⟩
  · linarith [(abs_le.mp hradius).2]
  · rw [Nat.cast_sub hk]
    linarith [(abs_le.mp hradius).1]

private def ValidSlots (t : ZenoTree) : Prop :=
  (∀ j < t.root.count, t.root.firstSlot ≤ t.slot j ∧ t.slot j < t.root.firstSlot + t.root.width) ∧
    StrictMonoOn t.slot (Set.Iio t.root.count)

private theorem validLeaf (s : Subproblem) (hfit : s.count ≤ s.width) :
    ValidSlots (.leaf s) := by
  constructor
  · intro j hj
    change s.firstSlot ≤ s.firstSlot + j * s.width / s.count ∧
      s.firstSlot + j * s.width / s.count < s.firstSlot + s.width
    refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
    have hw : 0 < s.width := lt_of_lt_of_le (Nat.zero_lt_of_lt hj) hfit
    have h := Nat.mul_lt_mul_of_pos_right hj hw
    exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hj)).2 (by simpa only [Nat.mul_comm] using h)
  · intro i hi j hj hij
    have hj' : j < s.count := hj
    have hcount := Nat.zero_lt_of_lt hj'
    change s.firstSlot + i * s.width / s.count < s.firstSlot + j * s.width / s.count
    apply Nat.add_lt_add_left
    apply (Nat.le_div_iff_mul_le hcount).2
    calc
      (i * s.width / s.count + 1) * s.count ≤ i * s.width + s.count := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ (i + 1) * s.width := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ j * s.width := Nat.mul_le_mul_right _ hij

private theorem buildRoot (n : ℕ) (ε : ℝ) (priority : Priority) (fuel : ℕ)
    (s : Subproblem) : (buildZenoTree n ε priority fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      rw [buildZenoTree]
      split <;> rfl

private theorem validBranch (s : Subproblem) (k w : ℕ) (l r : ZenoTree)
    (hl : ValidSlots l) (hr : ValidSlots r) (hk : k ≤ s.count) (hw : w ≤ s.width)
    (hlCount : l.root.count = k) (hrCount : r.root.count = s.count - k)
    (hlFirst : l.root.firstSlot = s.firstSlot) (hrFirst : r.root.firstSlot = s.firstSlot + w)
    (hlWidth : l.root.width = w) (hrWidth : r.root.width = s.width - w) :
    ValidSlots (.branch s k l r) := by
  have hleft (j) (hj : j < k) : s.firstSlot ≤ l.slot j ∧ l.slot j < s.firstSlot + w := by
    simpa only [hlFirst, hlWidth] using hl.1 j (by rwa [hlCount])
  have hright (j) (hj : j < s.count - k) :
      s.firstSlot + w ≤ r.slot j ∧ r.slot j < s.firstSlot + s.width := by
    have h := hr.1 j (by rwa [hrCount])
    rw [hrFirst, hrWidth] at h
    omega
  constructor
  · intro j hj
    have hj' : j < s.count := hj
    change s.firstSlot ≤ (if j < k then l.slot j else r.slot (j - k)) ∧
      (if j < k then l.slot j else r.slot (j - k)) < s.firstSlot + s.width
    by_cases h : j < k
    · rw [if_pos h]
      have := hleft j h
      omega
    · rw [if_neg h]
      have := hright (j - k) (by omega)
      omega
  · intro i hi j hj hij
    have hj' : j < s.count := hj
    change (if i < k then l.slot i else r.slot (i - k)) <
      (if j < k then l.slot j else r.slot (j - k))
    by_cases h : j < k
    · rw [if_pos (hij.trans h), if_pos h]
      exact hl.2 (by show i < l.root.count; omega) (by show j < l.root.count; omega) hij
    · rw [if_neg h]
      by_cases hi' : i < k
      · rw [if_pos hi']
        exact (hleft i hi').2.trans_le (hright (j - k) (by omega)).1
      · rw [if_neg hi']
        exact hr.2 (by show i - k < r.root.count; omega)
          (by show j - k < r.root.count; omega) (by omega)

private theorem buildValid (m n : ℕ) (ε : ℝ) (p : Priority)
    (hcap : (1 + ε) * (n : ℝ) ≤ m) :
    ∀ (fuel : ℕ) (s : Subproblem), s.firstRank + s.count ≤ n →
      m / 2 ^ s.level ≤ s.width → s.count ≤ s.width →
      ValidSlots (buildZenoTree n ε p fuel s) := by
  intro fuel
  induction fuel with
  | zero => exact fun s _ _ hfit => validLeaf s hfit
  | succ fuel ih =>
      intro s hrank hwidth hfit
      let cs := s.candidates n ε
      let score := fun j => p s.level (s.firstRank + j)
      let j := cs.foldl (fun best j => if score j < score best then j else best) (cs.headD 0)
      let k := j + 1
      let w := s.width / 2
      let sl : Subproblem := ⟨s.level + 1, s.firstRank, k, s.firstSlot, w⟩
      let sr : Subproblem := ⟨s.level + 1, s.firstRank + k, s.count - k,
        s.firstSlot + w, s.width - w⟩
      let l := buildZenoTree n ε p fuel sl
      let r := buildZenoTree n ε p fuel sr
      change ValidSlots (if cs.length ≤ 4 then .leaf s else .branch s k l r)
      by_cases hstop : cs.length ≤ 4
      · rw [if_pos hstop]
        exact validLeaf s hfit
      · rw [if_neg hstop]
        have hj : j ∈ cs := pivotMem s n ε p hstop
        have hk : k ≤ s.count := candidateLtCount hj
        have hcs := candidatesLengthLe s n ε
        have hn : 2 ≤ n := by change ¬ cs.length ≤ 4 at hstop; change cs.length ≤ s.count at hcs; omega
        obtain ⟨hlfit, hrfit⟩ := splitCountsFit m n ε hn hcap s j hj
        have hw : m / 2 ^ (s.level + 1) ≤ w := by
          rw [pow_succ, ← Nat.div_div_eq_div_mul]
          exact Nat.div_le_div_right hwidth
        have hwright : w ≤ s.width - w := by dsimp [w]; omega
        have hleft : ValidSlots l :=
          ih sl (by change s.firstRank + k ≤ n; omega) hw (hlfit.trans hw)
        have hright : ValidSlots r :=
          ih sr (by change s.firstRank + k + (s.count - k) ≤ n; omega)
            (hw.trans hwright) (hrfit.trans (hw.trans hwright))
        have hl : l.root = sl := buildRoot n ε p fuel sl
        have hr : r.root = sr := buildRoot n ε p fuel sr
        exact validBranch s k w l r hleft hright hk (by dsimp [w]; omega)
          (by rw [hl]) (by rw [hr]) (by rw [hl]) (by rw [hr]) (by rw [hl]) (by rw [hr])

private noncomputable def canonicalLayout (m n : ℕ) (ε : ℝ) (p : Priority) (hε : 0 < ε)
    (hcap : (1 + ε) * (n : ℝ) ≤ m) : Layout m n := by
  let t := zenoTree m n ε p
  let s : Subproblem := ⟨0, 0, n, 0, m⟩
  have hn : n ≤ m := by
    have h : (n : ℝ) ≤ m := by nlinarith [mul_nonneg hε.le (Nat.cast_nonneg n)]
    exact_mod_cast h
  have hv : ValidSlots t := buildValid m n ε p hcap _ s (by simp [s]) (by simp [s]) hn
  have hroot : t.root = s := buildRoot n ε p _ s
  refine OrderEmbedding.ofStrictMono (fun j => ⟨t.slot j.val, ?_⟩) ?_
  · have hj : j.val < t.root.count := by rw [hroot]; exact j.isLt
    simpa [hroot, s] using (hv.1 j.val hj).2
  · intro i j hij
    exact hv.2 (by show i.val < t.root.count; rw [hroot]; exact i.isLt)
      (by show j.val < t.root.count; rw [hroot]; exact j.isLt) hij

private theorem foldCompareCongr (f g : ℕ → ℕ) (P : ℕ → Prop)
    (hcmp : ∀ i j, P i → P j → (f i < f j ↔ g i < g j)) :
    ∀ (xs : List ℕ) (best : ℕ), P best → (∀ x ∈ xs, P x) →
      xs.foldl (fun a x => if f x < f a then x else a) best =
        xs.foldl (fun a x => if g x < g a then x else a) best := by
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
      intro best hbest hxs
      have hx := hxs x (by simp)
      have ht : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      rw [List.foldl_cons, List.foldl_cons]
      have hc := hcmp x best hx hbest
      by_cases h : f x < f best
      · rw [if_pos h, if_pos (hc.mp h)]
        exact ih x hx ht
      · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]
        exact ih best hbest ht

private theorem buildPriorityCongr (N n L : ℕ) (ε : ℝ) (p p' : Priority)
    (hcmp : ∀ l < L, ∀ i < n, ∀ j < n, p l i < p l j ↔ p' l i < p' l j) :
    ∀ (fuel : ℕ) (s : Subproblem), s.level + fuel ≤ L → s.firstRank + s.count ≤ n →
      buildZenoTree N ε p fuel s = buildZenoTree N ε p' fuel s := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
      intro s hlevel hrank
      let cs := s.candidates N ε
      let score := fun j => p s.level (s.firstRank + j)
      let score' := fun j => p' s.level (s.firstRank + j)
      let step := fun (f : ℕ → ℕ) a j => if f j < f a then j else a
      let root := fun (pr : Priority) (j : ℕ) =>
        let k := j + 1
        let w := s.width / 2
        let sl : Subproblem := ⟨s.level + 1, s.firstRank, k, s.firstSlot, w⟩
        let sr : Subproblem := ⟨s.level + 1, s.firstRank + k, s.count - k,
          s.firstSlot + w, s.width - w⟩
        ZenoTree.branch s k (buildZenoTree N ε pr fuel sl) (buildZenoTree N ε pr fuel sr)
      change (if cs.length ≤ 4 then .leaf s else root p (cs.foldl (step score) (cs.headD 0))) =
        (if cs.length ≤ 4 then .leaf s else root p' (cs.foldl (step score') (cs.headD 0)))
      by_cases hstop : cs.length ≤ 4
      · rw [if_pos hstop, if_pos hstop]
      · rw [if_neg hstop, if_neg hstop]
        have hvalid (j) (hj : j ∈ cs) : j < s.count := candidateLtCount hj
        have hhead : cs.headD 0 ∈ cs := by
          cases hcs : cs with
          | nil => simp [hcs] at hstop
          | cons j js => simp
        have hon (i j) (hi : i ∈ cs) (hj : j ∈ cs) : score i < score j ↔ score' i < score' j :=
          hcmp s.level (by omega) (s.firstRank + i) (by have := hvalid i hi; omega)
            (s.firstRank + j) (by have := hvalid j hj; omega)
        have hpivot : cs.foldl (step score) (cs.headD 0) = cs.foldl (step score') (cs.headD 0) :=
          foldCompareCongr score score' (fun j => j ∈ cs) hon cs (cs.headD 0) hhead fun _ hx => hx
        rw [← hpivot]
        let j := cs.foldl (step score) (cs.headD 0)
        have hk : j + 1 ≤ s.count := candidateLtCount (pivotMem s N ε p hstop)
        dsimp only [root]
        rw [ih _ (by change s.level + 1 + fuel ≤ L; omega)
            (by change s.firstRank + (j + 1) ≤ n; omega),
          ih _ (by change s.level + 1 + fuel ≤ L; omega)
            (by change s.firstRank + (j + 1) + (s.count - (j + 1)) ≤ n; omega)]

private theorem rankLeSlot {m n : ℕ} (a : Layout m n) (i : Fin n) : i.val ≤ (a i).val := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
          have h : (a i.castSucc).val < (a i.succ).val :=
            a.strictMono Fin.castSucc_lt_succ
          change i.val + 1 ≤ (a i.succ).val
          exact (Nat.add_le_add_right ih 1).trans h

private theorem slotLeRankOffset {m n : ℕ} (a : Layout m n) (i : Fin n) :
    (a i).val + n ≤ m + i.val := by
  let rev : Layout m n := OrderEmbedding.ofStrictMono (fun j => (a j.rev).rev) fun _ _ hj =>
    Fin.rev_lt_rev.mpr (a.strictMono (Fin.rev_lt_rev.mpr hj))
  have h := rankLeSlot rev i.rev
  change i.rev.val ≤ (a i.rev.rev).rev.val at h
  simp only [Fin.rev_rev, Fin.val_rev] at h
  have hi := i.isLt
  have ha := (a i).isLt
  omega

private theorem expectationMap {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    expectation (p.map g) f = expectation p (f ∘ g) := by
  classical
  unfold expectation
  simp only [PMF.map_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : (if b = g a then p a else 0) ≠ ⊤ := by
    split <;> simp [PMF.apply_ne_top]
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite, Finset.sum_ite_eq']

private theorem expectationBind {α β : Type} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → PMF β) (f : β → ℝ) :
    expectation (p.bind g) f = expectation p (fun a => expectation (g a) f) := by
  unfold expectation
  simp only [PMF.bind_apply, tsum_fintype]
  have hfinite (b : β) (a : α) : p a * g a b ≠ ⊤ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun a _ => hfinite _ a), ENNReal.toReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, Finset.mul_sum]

private theorem uniformExpectation {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectation (PMF.uniformOfFintype α) f = mean f := by
  simp only [expectation, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, mean, div_eq_mul_inv]
  exact mul_comm _ _

private theorem expectationMono {α : Type} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : expectation p f ≤ expectation p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

private theorem fixedLayoutErase {M K a : ℕ} (η : ℝ) (r : Fin (K + 1))
    (t : PriorityTable M (K + 1)) (ha : a ≤ K) :
    fixedAmbientLayout M K a η (t.priority.erase r) =
      fixedAmbientLayout M K a η (eraseTable r t).priority := by
  unfold fixedAmbientLayout
  split
  · rfl
  · have he := buildPriorityCongr K K (Nat.log2 M + 1) η (t.priority.erase r)
        (eraseTable r t).priority (fun _ hl _ hi _ hj => erasePriorityLt r t hl hi hj)
        (Nat.log2 M + 1) ⟨0, 0, a, 0, M⟩ (by simp) (by simpa)
    simp only [he]

private theorem fixedLayoutDoubleErase {M K a : ℕ} (η : ℝ) (r₁ : Fin (K + 2))
    (r₂ : Fin (K + 1)) (t : PriorityTable M (K + 2)) (ha : a ≤ K) :
    fixedAmbientLayout M (K + 1) a η ((t.priority.erase r₁).erase r₂) =
      fixedAmbientLayout M (K + 1) a η ((eraseTable r₁ t).priority.erase r₂) := by
  unfold fixedAmbientLayout
  split
  · rfl
  · have hcmp (l) (hl : l < Nat.log2 M + 1) (i) (hi : i < K) (j) (hj : j < K) :
        (t.priority.erase r₁).erase r₂ l i < (t.priority.erase r₁).erase r₂ l j ↔
        (eraseTable r₁ t).priority.erase r₂ l i < (eraseTable r₁ t).priority.erase r₂ l j := by
      simp only [Priority.erase, dif_pos hi, dif_pos hj]
      exact erasePriorityLt r₁ t hl (r₂.succAbove ⟨i, hi⟩).isLt (r₂.succAbove ⟨j, hj⟩).isLt
    have he := buildPriorityCongr (K + 1) K (Nat.log2 M + 1) η
        ((t.priority.erase r₁).erase r₂) ((eraseTable r₁ t).priority.erase r₂) hcmp
        (Nat.log2 M + 1) ⟨0, 0, a, 0, M⟩ (by simp) (by simpa)
    simp only [he]

private noncomputable def fixedTyped (M K : ℕ) (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (K : ℝ) ≤ M) (p : Priority) : Layout M K :=
  if K < 32 ∨ η * K ≤ 2 then
    (Fin.castLEOrderEmb (by
      exact_mod_cast (show (K : ℝ) ≤ M by nlinarith [mul_nonneg hη.le (show (0 : ℝ) ≤ K by positivity)])))
  else canonicalLayout M K η p hη hcap

private theorem fixedTyped_slots (M K : ℕ) (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (K : ℝ) ≤ M) (p : Priority) :
    (fixedTyped M K η hη hcap p).slots = fixedAmbientLayout M K K η p := by
  unfold fixedTyped fixedAmbientLayout
  split <;> rfl

private def cropRank {m d n : ℕ} (hn : n ≤ d) (q : Fin (m + 1)) (i : Fin n) : Fin (m + d) :=
  ⟨q.val + i.val, by have := q.isLt; have := i.isLt; omega⟩

private noncomputable def dummyCrop {m d n : ℕ} (hn : n ≤ d) (q : Fin (m + 1))
    (a : Layout (2 * m) (m + d)) : Layout m n := by
  have hlo (i : Fin n) : q.val ≤ (a (cropRank hn q i)).val := by
    have h := rankLeSlot a (cropRank hn q i)
    change q.val + i.val ≤ _ at h
    omega
  refine OrderEmbedding.ofStrictMono (fun i => ⟨(a (cropRank hn q i)).val - q.val, ?_⟩) ?_
  · have h := slotLeRankOffset a (cropRank hn q i)
    change (a (cropRank hn q i)).val + (m + d) ≤ 2 * m + (q.val + i.val) at h
    have := i.isLt
    omega
  · intro i j hij
    have h : (a (cropRank hn q i)).val < (a (cropRank hn q j)).val :=
      a.strictMono (show q.val + i.val < q.val + j.val from Nat.add_lt_add_left hij _)
    have h₀ := hlo i
    change (a (cropRank hn q i)).val - q.val < (a (cropRank hn q j)).val - q.val
    omega

private theorem dummyCrop_slots {m d n : ℕ} (hn : n ≤ d) (q : Fin (m + 1))
    (a : Layout (2 * m) (m + d)) (i : Fin n) :
    (dummyCrop hn q a).slots i = a.slots (cropRank hn q i) - q.val := rfl

private noncomputable def dummyMarginal {m d : ℕ} (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (m + d : ℕ) ≤ (2 * m : ℕ)) (n : ℕ) (hn : n ≤ d) : PMF (Layout m n) :=
  (PMF.uniformOfFintype (Fin (m + 1))).bind fun q =>
    (PMF.uniformOfFintype (PriorityTable (2 * m) (m + d))).map fun t =>
      dummyCrop hn q (fixedTyped (2 * m) (m + d) η hη hcap t.priority)

private noncomputable def dummyPair {m d n : ℕ} (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (m + d : ℕ) ≤ (2 * m : ℕ)) (hn : n + 1 ≤ d)
    (q : Fin (m + 1)) (r : Fin (n + 1)) (t : PriorityTable (2 * m) (m + d + 1)) :
    Layout m n × Layout m (n + 1) :=
  (dummyCrop (by omega) q (fixedTyped (2 * m) (m + d) η hη hcap
      (t.priority.erase (⟨q.val + r.val, by have := q.isLt; have := r.isLt; omega⟩ : Fin (m+d+1)))),
    dummyCrop hn q (fixedTyped (2 * m) (m + d) η hη hcap
      (t.priority.erase (⟨q.val + n + 1, by have := q.isLt; omega⟩ : Fin (m+d+1)))))

private theorem dummyPair_raw {m d n : ℕ} (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (m + d : ℕ) ≤ (2 * m : ℕ)) (hn : n + 1 ≤ d)
    (q : Fin (m + 1)) (r : Fin (n + 1)) (t : PriorityTable (2 * m) (m + d + 1)) :
    toRawPair (dummyPair η hη hcap hn q r t) = fixedShiftPair η hn q r t := by
  apply Prod.ext <;> funext i <;>
    simp only [dummyPair, toRawPair, fixedShiftPair, dummyCrop_slots, fixedTyped_slots, cropRank]

private theorem dummyCrop_erase {m d n : ℕ} (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (m+d : ℕ) ≤ (2*m : ℕ)) (hn : n ≤ d) (q : Fin (m+1))
    (x : Fin (m+d+1)) (t : PriorityTable (2*m) (m+d+1)) :
    dummyCrop hn q (fixedTyped (2*m) (m+d) η hη hcap (t.priority.erase x)) =
    dummyCrop hn q (fixedTyped (2*m) (m+d) η hη hcap (eraseTable x t).priority) := by
  ext i
  change (dummyCrop hn q _).slots i = (dummyCrop hn q _).slots i
  simp only [dummyCrop_slots, fixedTyped_slots, fixedLayoutErase η x t le_rfl]

private noncomputable def dummyCoupling {m d : ℕ} (η : ℝ) (hη : 0 < η)
    (hcap : (1 + η) * (m + d : ℕ) ≤ (2 * m : ℕ)) (n : ℕ) (hn : n+1 ≤ d) (r : Fin (n+1)) :
    Coupling (dummyMarginal η hη hcap n (by omega)) (dummyMarginal η hη hcap (n+1) hn) where
  joint := (PMF.uniformOfFintype (Fin (m+1))).bind fun q =>
    (PMF.uniformOfFintype (PriorityTable (2*m) (m+d+1))).map (dummyPair η hη hcap hn q r)
  fst_law := by
    unfold dummyMarginal
    rw [PMF.map_bind]
    congr 1
    funext q
    let x : Fin (m+d+1) := ⟨q.val+r.val, by have := q.isLt; have := r.isLt; omega⟩
    have he : Prod.fst ∘ dummyPair η hη hcap hn q r =
        (fun t => dummyCrop (by omega : n ≤ d) q (fixedTyped (2*m) (m+d) η hη hcap t.priority)) ∘ eraseTable x :=
      funext (dummyCrop_erase η hη hcap (by omega) q x)
    rw [PMF.map_comp, he, ← PMF.map_comp, eraseTableUniform]
  snd_law := by
    unfold dummyMarginal
    rw [PMF.map_bind]
    congr 1
    funext q
    let z : Fin (m+d+1) := ⟨q.val+n+1, by have := q.isLt; omega⟩
    have he : Prod.snd ∘ dummyPair η hη hcap hn q r =
        (fun t => dummyCrop hn q (fixedTyped (2*m) (m+d) η hη hcap t.priority)) ∘ eraseTable z :=
      funext (dummyCrop_erase η hη hcap hn q z)
    rw [PMF.map_comp, he, ← PMF.map_comp, eraseTableUniform]
private theorem succAbove_val {k : ℕ} (r : Fin (k + 1)) (i : Fin k) :
    (r.succAbove i).val = if i.val < r.val then i.val else i.val + 1 := by
  by_cases h : i.castSucc < r
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    exact (if_pos h).symm
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact (if_neg h).symm

private theorem erase_comm {k : ℕ} (p : Priority) (x z : Fin (k + 2)) (a b : Fin (k + 1))
    (hx : a.val = x.val) (hz : b.val + 1 = z.val) (hab : a ≤ b) :
    (p.erase x).erase b = (p.erase z).erase a := by
  funext l j
  by_cases hj : j < k
  · let i : Fin k := ⟨j, hj⟩
    have he : x.succAbove (b.succAbove i) = z.succAbove (a.succAbove i) := by
      apply Fin.ext
      have hab' : a.val ≤ b.val := hab
      simp only [succAbove_val, ← hx, ← hz]
      split_ifs <;> omega
    unfold Priority.erase
    simp only [dif_pos hj, dif_pos (b.succAbove ⟨j, hj⟩).isLt, dif_pos (a.succAbove ⟨j, hj⟩).isLt]
    change p l (x.succAbove (b.succAbove i)).val = p l (z.succAbove (a.succAbove i)).val
    rw [he]
  · simp [Priority.erase, hj]

private theorem windowCostLe {m n k : ℕ} (_h : m+n ≤ k) (q : Fin (m+1)) (r : Fin (n+1))
    (a b : Fin (k+1)) (ha : a.val = q.val+r.val) (hb : b.val = q.val+n)
    (v : RawLayout k) (x z : RawLayout (k+1)) :
    editCost r
      (fun i => x ⟨q.val+i.val, by have := q.isLt; have := i.isLt; omega⟩ - q.val)
      (fun i => z ⟨q.val+i.val, by have := q.isLt; have := i.isLt; omega⟩ - q.val) ≤
      editCost b v x + editCost a v z := by
  classical
  let f : Fin n → Fin k := fun i => ⟨q.val+i.val, by have := q.isLt; have := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)
  have hbx (i : Fin n) : b.succAbove (f i) = ⟨q.val+i.val, by have := (f i).isLt; exact Nat.lt_succ_of_lt this⟩ := by
    apply Fin.ext
    rw [succAbove_val, if_pos]
    change q.val + i.val < b.val
    have := i.isLt
    omega
  have haz (i : Fin n) : a.succAbove (f i) =
      ⟨q.val+(r.succAbove i).val, by have := q.isLt; have := (r.succAbove i).isLt; omega⟩ := by
    apply Fin.ext
    have hval : (f i).val = q.val + i.val := rfl
    simp only [succAbove_val, hval, ha]
    split_ifs <;> omega
  let B := Finset.univ.filter fun i => v i ≠ x (b.succAbove i)
  let A := Finset.univ.filter fun i => v i ≠ z (a.succAbove i)
  have hcard : (Finset.univ.filter (fun i : Fin n =>
      x (b.succAbove (f i)) - q.val ≠ z (a.succAbove (f i)) - q.val)).card ≤ (B ∪ A).card := by
    apply Finset.card_le_card_of_injOn f _ hf.injOn
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hnot
    have hxx : v (f i) = x (b.succAbove (f i)) := by
      by_contra hne
      exact hnot (Finset.mem_union_left A (by simp [B, hne]))
    have hzz : v (f i) = z (a.succAbove (f i)) := by
      by_contra hne
      exact hnot (Finset.mem_union_right B (by simp [A, hne]))
    exact hi (congrArg (· - q.val) (hxx.symm.trans hzz))
  simp only [hbx, haz] at hcard
  have hbnd := hcard.trans (Finset.card_union_le B A)
  unfold editCost
  dsimp only
  change 1 + _ ≤ (1 + B.card) + (1 + A.card)
  omega

private theorem meanMapUniform {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β) (g : β → ℝ) (hf : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β) :
    mean (fun x => g (f x)) = mean g := by
  rw [← uniformExpectation (fun x => g (f x)), ← uniformExpectation g]
  change expectation (PMF.uniformOfFintype α) (g ∘ f) = _
  rw [← expectationMap, hf]

private theorem meanShiftLe {m n k : ℕ} (h : m+n ≤ k) (r : Fin (n+1))
    (f : Fin (k+1) → ℝ) (hf : ∀ j, 0 ≤ f j) (hk : k+1 ≤ 2*(m+1)) :
    mean (fun q : Fin (m+1) => f ⟨q.val+r.val, by have := q.isLt; have := r.isLt; omega⟩) ≤ 2 * mean f := by
  classical
  let a : Fin (m+1) → Fin (k+1) := fun q => ⟨q.val+r.val, by have := q.isLt; have := r.isLt; omega⟩
  have hinj : Function.Injective a := by
    intro x y he
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val he)
  change mean (f ∘ a) ≤ _
  unfold mean
  simp only [Fintype.card_fin, Function.comp_apply]
  have hsum : (∑ j, f j) ≥ 0 := Finset.sum_nonneg fun j _ => hf j
  calc
    _ ≤ (∑ j, f j) / ((m+1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← Finset.sum_image hinj.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hf j
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh : ((k+1 : ℕ) : ℝ) ≤ 2 * ((m+1 : ℕ) : ℝ) := by exact_mod_cast hk
      simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hh hsum

private theorem swapCost {m n k : ℕ} (h : m+n ≤ k) (η : ℝ) (q : Fin (m+1)) (r : Fin (n+1)) :
    let a : Fin (k+1) := ⟨q.val+r.val, by have := q.isLt; have := r.isLt; omega⟩
    let b : Fin (k+1) := ⟨q.val+n, by have := q.isLt; omega⟩
    let x : Fin (k+2) := a.castSucc
    let z : Fin (k+2) := b.succ
    mean (fun t : PriorityTable (2*m) (k+2) =>
      editCost r
        (fun i => fixedAmbientLayout (2*m) (k+1) (k+1) η (t.priority.erase x)
          ⟨q.val+i.val, by have := q.isLt; have := i.isLt; omega⟩ - q.val)
        (fun i => fixedAmbientLayout (2*m) (k+1) (k+1) η (t.priority.erase z)
          ⟨q.val+i.val, by have := q.isLt; have := i.isLt; omega⟩ - q.val)) ≤
      fixedAmbientEditCost (2*m) k η b + fixedAmbientEditCost (2*m) k η a := by
  dsimp only
  let a : Fin (k+1) := ⟨q.val+r.val, by have := q.isLt; have := r.isLt; omega⟩
  let b : Fin (k+1) := ⟨q.val+n, by have := q.isLt; omega⟩
  let gx := fun t : PriorityTable (2*m) (k+1) =>
    (editCost b (fixedAmbientPair (2*m) k η b t).1 (fixedAmbientPair (2*m) k η b t).2 : ℝ)
  let gz := fun t : PriorityTable (2*m) (k+1) =>
    (editCost a (fixedAmbientPair (2*m) k η a t).1 (fixedAmbientPair (2*m) k η a t).2 : ℝ)
  change _ ≤ mean gx + mean gz
  rw [← meanMapUniform (eraseTable a.castSucc) gx (eraseTableUniform _),
    ← meanMapUniform (eraseTable b.succ) gz (eraseTableUniform _)]
  unfold mean at *
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro t _
  dsimp only [gx, gz, fixedAmbientPair]
  rw [← fixedLayoutErase η a.castSucc t le_rfl, ← fixedLayoutErase η b.succ t le_rfl,
    ← fixedLayoutDoubleErase η a.castSucc b t le_rfl, ← fixedLayoutDoubleErase η b.succ a t le_rfl]
  have hab : a ≤ b := by change q.val + r.val ≤ q.val+n; have := r.isLt; omega
  rw [← erase_comm t.priority a.castSucc b.succ a b rfl rfl hab]
  exact_mod_cast windowCostLe h q r a b rfl rfl _ _ _

set_option maxHeartbeats 1200000 in
theorem solution (m d : ℕ) (η : ℝ) (hd : d ≤ m) (hη : 0 < η) (hη₁ : η < 1)
    (hcap : (1 + η) * (m + d : ℕ) ≤ (2 * m : ℕ)) :
    ∃ A : HistoryIndependent m d, A.symmetric ∧
      Realizes A (fun n r => fixedShiftZenoLaw m d n η r) ∧
      ∀ (n : ℕ) (h : n + 1 ≤ d) (r : Fin (n + 1)),
        A.insertCost h r ≤ 4 * mean (fixedAmbientEditCost (2 * m) (m + d - 1) η) := by
  let A : HistoryIndependent m d :=
    ⟨dummyMarginal η hη hcap, dummyCoupling η hη hcap, dummyCoupling η hη hcap⟩
  refine ⟨A, fun _ _ _ => rfl, ?_, ?_⟩
  · intro n hn r
    change ((PMF.uniformOfFintype (Fin (m+1))).bind fun q =>
        (PMF.uniformOfFintype (PriorityTable (2*m) (m+d+1))).map (dummyPair η hη hcap hn q r)).map
      toRawPair = _
    simp only [PMF.map_bind, PMF.map_comp, fixedShiftZenoLaw, dif_pos hn]
    congr 1
    funext q
    congr 1
    funext t
    exact dummyPair_raw η hη hcap hn q r t
  · intro n hn r
    change expectation ((PMF.uniformOfFintype (Fin (m+1))).bind fun q =>
      (PMF.uniformOfFintype (PriorityTable (2*m) (m+d+1))).map (dummyPair η hη hcap hn q r))
      (fun ab => (editCost r ab.1.slots ab.2.slots : ℝ)) ≤ _
    rw [expectationBind, uniformExpectation]
    simp_rw [expectationMap, uniformExpectation]
    simp only [Function.comp_def]
    have hh (q : Fin (m+1)) (t : PriorityTable (2*m) (m+d+1)) :
        (editCost r (dummyPair η hη hcap hn q r t).1.slots (dummyPair η hη hcap hn q r t).2.slots : ℝ) =
        editCost r (fixedShiftPair η hn q r t).1 (fixedShiftPair η hn q r t).2 :=
      congrArg (fun ab : LayoutPair n => (editCost r ab.1 ab.2 : ℝ)) (dummyPair_raw η hη hcap hn q r t)
    simp_rw [hh]
    clear hh
    obtain ⟨k, hk⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
    subst d
    simp only [Nat.add_succ, Nat.succ_sub_one]
    let f := fixedAmbientEditCost (2*m) (m+k) η
    let last : Fin (n+1) := Fin.last n
    let ramp := fun (j : Fin (n+1)) (q : Fin (m+1)) =>
      f ⟨q.val+j.val, by have := q.isLt; have := j.isLt; omega⟩
    have hf (j) : 0 ≤ f j := by unfold f fixedAmbientEditCost mean; positivity
    have hlen : m + k + 1 ≤ 2*(m+1) := by omega
    have hle (q : Fin (m+1)) :
        mean (fun t : PriorityTable (2*m) (m+k+2) =>
          (editCost r (fixedShiftPair η hn q r t).1 (fixedShiftPair η hn q r t).2 : ℝ)) ≤
          ramp last q + ramp r q := swapCost (m := m) (n := n) (k := m+k) (by omega) η q r
    calc
      _ ≤ mean (fun q => ramp last q + ramp r q) := by
        unfold mean
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ => hle q) (by positivity)
      _ = mean (ramp last) + mean (ramp r) := by
        unfold mean
        rw [Finset.sum_add_distrib, add_div]
      _ ≤ 2 * mean f + 2 * mean f :=
        add_le_add (meanShiftLe (by omega) last f hf hlen) (meanShiftLe (by omega) r f hf hlen)
      _ = _ := by unfold f; ring

