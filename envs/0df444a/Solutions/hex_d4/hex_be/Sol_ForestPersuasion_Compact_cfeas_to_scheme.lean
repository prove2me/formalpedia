-- Prove2me | solution 1 for ForestPersuasion.Compact.cfeas_to_scheme
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:50:51.210915+00:00
-- url     : https://prove2.me/submissions/c600a3bf-7207-458f-ac2e-8768252f324c

import Definitions.hex_61.hex_70.Def_ForestPersuasion_Compact_LP

open Classical

namespace FPCS

set_option linter.unusedSectionVars false
variable {N : ℕ} {M : Type} [Fintype M]

/-- Value of the parent of `ξ` (or the root value `r`). -/
noncomputable def pv (par : Fin N → Option (Fin N)) (s : Fin N → M) (r : M) (ξ : Fin N) : M :=
  match par ξ with
  | none => r
  | some p => s p

def AncClosed (par : Fin N → Option (Fin N)) (A : Finset (Fin N)) : Prop :=
  ∀ ξ ∈ A, ∀ p, par ξ = some p → p ∈ A

def Agree (A : Finset (Fin N)) (s t : Fin N → M) : Prop := ∀ ξ ∈ A, s ξ = t ξ

noncomputable def weight (par : Fin N → Option (Fin N)) (T : Fin N → M → M → ℝ) (r : M)
    (s : Fin N → M) : ℝ :=
  ∏ ξ, T ξ (pv par s r ξ) (s ξ)

theorem pv_agree (par : Fin N → Option (Fin N)) {A : Finset (Fin N)} (hA : AncClosed par A)
    {s t : Fin N → M} (h : Agree A s t) (r : M) {ξ : Fin N} (hξ : ξ ∈ A) :
    pv par s r ξ = pv par t r ξ := by
  unfold pv
  cases hp : par ξ with
  | none => rfl
  | some p => exact h p (hA ξ hξ p hp)

theorem pv_agree' (par : Fin N → Option (Fin N)) {A : Finset (Fin N)}
    {s t : Fin N → M} (h : Agree A s t) (r : M) {ξ : Fin N}
    (hξ : ∀ p, par ξ = some p → p ∈ A) :
    pv par s r ξ = pv par t r ξ := by
  unfold pv
  cases hp : par ξ with
  | none => rfl
  | some p => exact h p (hξ p hp)

/-- Split a fiber sum according to the value at a new coordinate. -/
theorem fiber_split (A : Finset (Fin N)) {ℓ : Fin N} (hℓ : ℓ ∉ A) (t : Fin N → M)
    (G : (Fin N → M) → ℝ) :
    ∑ s ∈ Finset.univ.filter (fun s => Agree A s t), G s =
      ∑ m, ∑ s ∈ Finset.univ.filter (fun s => Agree (insert ℓ A) s (Function.update t ℓ m)),
        G s := by
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun s => Agree A s t)) (fun s => s ℓ) G]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ ξ hξ
    rcases Finset.mem_insert.mp hξ with rfl | hξ'
    · simp [h2]
    · rw [Function.update_of_ne (by rintro rfl; exact hℓ hξ')]
      exact h1 ξ hξ'
  · intro h
    refine ⟨fun ξ hξ => ?_, ?_⟩
    · rw [h ξ (Finset.mem_insert_of_mem hξ), Function.update_of_ne (by rintro rfl; exact hℓ hξ)]
    · rw [h ℓ (Finset.mem_insert_self _ _)]; simp

theorem agree_univ_iff (s t : Fin N → M) : Agree Finset.univ s t ↔ s = t := by
  constructor
  · intro h; funext ξ; exact h ξ (Finset.mem_univ _)
  · rintro rfl ξ _; rfl

/-- Generic normalization: summing the kernels outside an ancestor-closed set over its fiber
gives one. -/
theorem fiberNorm (par : Fin N → Option (Fin N)) (hwf : WellFounded (fun j i => par i = some j))
    (T : Fin N → M → M → ℝ) (hT : ∀ ξ p, ∑ m, T ξ p m = 1) (r : M) :
    ∀ (A : Finset (Fin N)), AncClosed par A → ∀ t : Fin N → M,
      ∑ s ∈ Finset.univ.filter (fun s => Agree A s t),
        ∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ) = 1 := by
  suffices H : ∀ k, ∀ (A : Finset (Fin N)), (Finset.univ \ A).card = k → AncClosed par A →
      ∀ t : Fin N → M, ∑ s ∈ Finset.univ.filter (fun s => Agree A s t),
        ∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ) = 1 from
    fun A hA t => H _ A rfl hA t
  intro k
  induction k with
  | zero =>
    intro A hk hA t
    have hAu : A = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
      exact Finset.eq_univ_of_forall (fun x => hk (Finset.mem_univ x))
    subst hAu
    have : Finset.univ.filter (fun s : Fin N → M => Agree Finset.univ s t) = {t} := by
      ext s; simp [agree_univ_iff]
    rw [this, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty]
  | succ k ih =>
    intro A hk hA t
    have hne : (Finset.univ \ A).Nonempty := by
      rw [← Finset.card_pos, hk]; omega
    obtain ⟨ℓ, hℓmem, hℓmin⟩ := hwf.has_min (↑(Finset.univ \ A) : Set (Fin N))
      (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx⟩)
    have hℓA : ℓ ∉ A := by simpa using hℓmem
    have hpar : ∀ p, par ℓ = some p → p ∈ A := by
      intro p hp
      by_contra hpA
      exact hℓmin p (by simpa using hpA) hp
    have hA' : AncClosed par (insert ℓ A) := by
      intro ξ hξ p hp
      rcases Finset.mem_insert.mp hξ with rfl | hξ
      · exact Finset.mem_insert_of_mem (hpar p hp)
      · exact Finset.mem_insert_of_mem (hA ξ hξ p hp)
    have hk' : (Finset.univ \ insert ℓ A).card = k := by
      have : Finset.univ \ A = insert ℓ (Finset.univ \ insert ℓ A) := by
        ext x; by_cases hx : x = ℓ <;> simp [hx, hℓA]
      rw [this, Finset.card_insert_of_notMem (by simp)] at hk
      omega
    have hsplit : Finset.univ \ A = insert ℓ (Finset.univ \ insert ℓ A) := by
      ext x; by_cases hx : x = ℓ <;> simp [hx, hℓA]
    rw [fiber_split A hℓA t]
    have : ∀ m, ∑ s ∈ Finset.univ.filter (fun s => Agree (insert ℓ A) s (Function.update t ℓ m)),
        ∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ) = T ℓ (pv par t r ℓ) m := by
      intro m
      rw [← mul_one (T ℓ (pv par t r ℓ) m), ← ih _ hk' hA' (Function.update t ℓ m),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [hsplit, Finset.prod_insert (by simp)]
      congr 1
      have h1 : s ℓ = m := by rw [hs ℓ (Finset.mem_insert_self _ _)]; simp
      have h2 : pv par s r ℓ = pv par t r ℓ := by
        apply pv_agree' par (A := A) _ r hpar
        intro ξ hξ
        rw [hs ξ (Finset.mem_insert_of_mem hξ),
          Function.update_of_ne (by rintro rfl; exact hℓA hξ)]
      rw [h1, h2]
    rw [Finset.sum_congr rfl (fun m _ => this m)]
    exact hT ℓ _

/-- Conditional-expectation lemma: functions of the `A`-coordinates do not distinguish two
weights with the same fiber sums. -/
theorem CEL [Inhabited M] (A : Finset (Fin N)) (Φ Γ1 Γ2 : (Fin N → M) → ℝ)
    (hΦ : ∀ s s', Agree A s s' → Φ s = Φ s')
    (h : ∀ t, ∑ s ∈ Finset.univ.filter (fun s => Agree A s t), Γ1 s =
      ∑ s ∈ Finset.univ.filter (fun s => Agree A s t), Γ2 s) :
    ∑ s, Φ s * Γ1 s = ∑ s, Φ s * Γ2 s := by
  let pad : (Fin N → M) → (Fin N → M) := fun s ξ => if ξ ∈ A then s ξ else default
  have key : ∀ (Γ : (Fin N → M) → ℝ), ∑ s, Φ s * Γ s =
      ∑ t, if pad t = t then Φ t * ∑ s ∈ Finset.univ.filter (fun s => Agree A s t), Γ s
        else 0 := by
    intro Γ
    rw [← Finset.sum_fiberwise Finset.univ pad (fun s => Φ s * Γ s)]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs with ht
    · rw [Finset.mul_sum]
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hs ξ hξ
          rw [← hs]; simp [pad, hξ]
        · intro hs
          rw [← ht]; funext ξ; simp only [pad]; split_ifs with hξ
          · exact hs ξ hξ
          · rfl
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        congr 1
        apply hΦ
        intro ξ hξ
        rw [← hs]; simp [pad, hξ]
    · apply Finset.sum_eq_zero
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exfalso; apply ht
      rw [← hs]; funext ξ; simp only [pad]; split_ifs <;> rfl
  rw [key Γ1, key Γ2]
  apply Finset.sum_congr rfl
  intro t _
  rw [h t]

/-- Fixing the coordinates in `A` and outside `A` determines the point. -/
theorem fiber_indicator (A : Finset (Fin N)) (t o : Fin N → M) :
    ∑ s ∈ Finset.univ.filter (fun s => Agree A s t),
      (if Agree (Finset.univ \ A) s o then (1 : ℝ) else 0) = 1 := by
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter (fun s => Agree A s t)).filter
      (fun s => Agree (Finset.univ \ A) s o) = {fun ξ => if ξ ∈ A then t ξ else o ξ} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      funext ξ
      split_ifs with hξ
      · exact h1 ξ hξ
      · exact h2 ξ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hξ⟩)
    · rintro rfl
      exact ⟨fun ξ hξ => by simp [hξ], fun ξ hξ => by simp [(Finset.mem_sdiff.mp hξ).2]⟩
  rw [this]; simp

theorem weight_split (par : Fin N → Option (Fin N)) (T : Fin N → M → M → ℝ) (r : M)
    (A : Finset (Fin N)) (s : Fin N → M) :
    weight par T r s = (∏ ξ ∈ A, T ξ (pv par s r ξ) (s ξ)) *
      ∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ) := by
  unfold weight
  rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ A)]

/-- One-step lemma: integrating out the coordinate `ℓ` against its kernel. -/
theorem OSL [Inhabited M] (par : Fin N → Option (Fin N))
    (hwf : WellFounded (fun j i => par i = some j))
    (T : Fin N → M → M → ℝ) (hT : ∀ ξ p, ∑ m, T ξ p m = 1) (r : M)
    (A : Finset (Fin N)) (hA : AncClosed par A) (ℓ : Fin N) (hℓA : ℓ ∉ A)
    (hℓ : ∀ p, par ℓ = some p → p ∈ A)
    (F : (Fin N → M) → ℝ) (hF : ∀ s s', Agree A s s' → F s = F s') (h : M → ℝ) :
    ∑ s, weight par T r s * F s * h (s ℓ) =
      ∑ s, weight par T r s * F s * ∑ m, T ℓ (pv par s r ℓ) m * h m := by
  have hA' : AncClosed par (insert ℓ A) := by
    intro ξ hξ p hp
    rcases Finset.mem_insert.mp hξ with rfl | hξ
    · exact Finset.mem_insert_of_mem (hℓ p hp)
    · exact Finset.mem_insert_of_mem (hA ξ hξ p hp)
  have hsplit : Finset.univ \ A = insert ℓ (Finset.univ \ insert ℓ A) := by
    ext x; by_cases hx : x = ℓ <;> simp [hx, hℓA]
  let Φ : (Fin N → M) → ℝ := fun s => (∏ ξ ∈ A, T ξ (pv par s r ξ) (s ξ)) * F s
  have hΦ : ∀ s s', Agree A s s' → Φ s = Φ s' := by
    intro s s' hss
    simp only [Φ]
    rw [hF s s' hss]
    congr 1
    apply Finset.prod_congr rfl
    intro ξ hξ
    rw [pv_agree par hA hss r hξ, hss ξ hξ]
  have e1 : ∀ s, weight par T r s * F s * h (s ℓ) =
      Φ s * ((∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ)) * h (s ℓ)) := by
    intro s; rw [weight_split par T r A s]; simp only [Φ]; ring
  have e2 : ∀ s, weight par T r s * F s * ∑ m, T ℓ (pv par s r ℓ) m * h m =
      Φ s * ((∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ)) *
        ∑ m, T ℓ (pv par s r ℓ) m * h m) := by
    intro s; rw [weight_split par T r A s]; simp only [Φ]; ring
  simp_rw [e1, e2]
  apply CEL A Φ _ _ hΦ
  intro t
  -- left fiber sum
  have hL : ∑ s ∈ Finset.univ.filter (fun s => Agree A s t),
      (∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ)) * h (s ℓ) =
      ∑ m, T ℓ (pv par t r ℓ) m * h m := by
    rw [fiber_split A hℓA t]
    apply Finset.sum_congr rfl
    intro m _
    rw [← mul_one (T ℓ (pv par t r ℓ) m * h m), ← fiberNorm par hwf T hT r _ hA' (Function.update t ℓ m),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have h1 : s ℓ = m := by rw [hs ℓ (Finset.mem_insert_self _ _)]; simp
    have h2 : pv par s r ℓ = pv par t r ℓ := by
      apply pv_agree' par (A := A) _ r hℓ
      intro ξ hξ
      rw [hs ξ (Finset.mem_insert_of_mem hξ),
        Function.update_of_ne (by rintro rfl; exact hℓA hξ)]
    rw [hsplit, Finset.prod_insert (by simp), h1, h2]
    ring
  have hR : ∑ s ∈ Finset.univ.filter (fun s => Agree A s t),
      (∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ)) * ∑ m, T ℓ (pv par s r ℓ) m * h m =
      ∑ m, T ℓ (pv par t r ℓ) m * h m := by
    have : ∀ s ∈ Finset.univ.filter (fun s => Agree A s t),
        (∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ)) * ∑ m, T ℓ (pv par s r ℓ) m * h m =
        (∏ ξ ∈ Finset.univ \ A, T ξ (pv par s r ξ) (s ξ)) * ∑ m, T ℓ (pv par t r ℓ) m * h m := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [pv_agree' par hs r hℓ]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, fiberNorm par hwf T hT r A hA t, one_mul]
  rw [hL, hR]

/-- Total mass of a Markov tree. -/
theorem weight_sum (par : Fin N → Option (Fin N)) (hwf : WellFounded (fun j i => par i = some j))
    (T : Fin N → M → M → ℝ) (hT : ∀ ξ p, ∑ m, T ξ p m = 1) (r : M) :
    ∑ s, weight par T r s = 1 := by
  have := fiberNorm par hwf T hT r ∅ (by intro ξ h; simp at h) (fun _ => r)
  · simpa [weight, Agree] using this

end FPCS

open Classical
open ForestPersuasion.Symmetric ForestPersuasion.Compact

namespace FPCS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

abbrev Wt (R : RawInstance) := Fin (R.n + 1) → Fin (R.n + 1) → St R.n → Fin (R.n + 1) → ℝ
abbrev Yt (R : RawInstance) := Fin (R.n + 1) → Fin R.n → St R.n → Fin (R.n + 1) → St R.n → ℝ

noncomputable def Dm (R : RawInstance) (Y : Yt R) (j : Fin (R.n + 1)) (ξ : Fin R.n) (a : St R.n)
    (x x' : Fin (R.n + 1)) : ℝ :=
  ∑ b, if x.val + beta R ξ b = x'.val then Y j ξ a x b else 0

noncomputable def ptrans (R : RawInstance) (W : Wt R) (Y : Yt R) (j : Fin (R.n + 1)) (a : St R.n)
    (ξ : Fin R.n) (x x' : Fin (R.n + 1)) : ℝ :=
  if parentNode R ξ = j ∧ 0 < W j ξ.castSucc a x then Dm R Y j ξ a x x' / W j ξ.castSucc a x
  else if x' = x then 1 else 0

def ppar (n : ℕ) (k : Fin (n + 1)) : Option (Fin (n + 1)) :=
  if h : k.val = 0 then none else some ⟨k.val - 1, by have := k.isLt; omega⟩

noncomputable def pT (R : RawInstance) (W : Wt R) (Y : Yt R) (j : Fin (R.n + 1)) (a : St R.n)
    (k x x' : Fin (R.n + 1)) : ℝ :=
  if h : k.val = 0 then (if x' = 0 then 1 else 0)
  else ptrans R W Y j a ⟨k.val - 1, by have := k.isLt; omega⟩ x x'

/-- The chain law of a node in state `a`. -/
noncomputable def Q (R : RawInstance) (W : Wt R) (Y : Yt R) (j : Fin (R.n + 1)) (a : St R.n)
    (c : Fin (R.n + 1) → Fin (R.n + 1)) : ℝ :=
  weight (ppar R.n) (pT R W Y j a) 0 c

/-- Child-state kernel. -/
noncomputable def K (R : RawInstance) (Y : Yt R) (j : Fin (R.n + 1)) (a : St R.n) (ξ : Fin R.n)
    (x x' : Fin (R.n + 1)) (b : St R.n) : ℝ :=
  if 0 < Dm R Y j ξ a x x' then
    (if x.val + beta R ξ b = x'.val then Y j ξ a x b else 0) / Dm R Y j ξ a x x'
  else if b = (0, 0) then 1 else 0

theorem ppar_wf (n : ℕ) : WellFounded (fun j i : Fin (n + 1) => ppar n i = some j) := by
  apply Subrelation.wf (r := fun j i : Fin (n + 1) => j.val < i.val) _
    (InvImage.wf (fun i : Fin (n + 1) => i.val) Nat.lt_wfRel.wf)
  intro j i h
  unfold ppar at h
  split_ifs at h with h0
  cases h
  simp only
  omega

theorem sum_ite_val {n : ℕ} (v : ℕ) (c : ℝ) :
    ∑ x' : Fin (n + 1), (if v = x'.val then c else 0) = if n < v then 0 else c := by
  split_ifs with hv
  · apply Finset.sum_eq_zero
    intro x' _
    have := x'.isLt
    rw [if_neg (by omega)]
  · rw [Finset.sum_eq_single ⟨v, by omega⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; apply hb; ext; simp [h]
    · simp

variable {R : RawInstance} {val : ℝ} {W : Wt R} {Y : Yt R}

theorem Dm_nonneg (h : CFeas R val W Y) (j ξ a x x') : 0 ≤ Dm R Y j ξ a x x' := by
  obtain ⟨-, -, hY, -⟩ := h
  apply Finset.sum_nonneg
  intro b _
  split_ifs
  · exact hY _ _ _ _ _
  · exact le_refl _

theorem Dm_le (h : CFeas R val W Y) (j ξ a x x') (hp : parentNode R ξ = j) :
    Dm R Y j ξ a x x' ≤ W j ξ.castSucc a x := by
  obtain ⟨-, -, hY, -, -, hout, -⟩ := h
  rw [← hout j ξ a x hp]
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · exact le_refl _
  · exact hY _ _ _ _ _

theorem Y_le (h : CFeas R val W Y) (j ξ a x b) (hp : parentNode R ξ = j) :
    Y j ξ a x b ≤ W j ξ.castSucc a x := by
  obtain ⟨-, -, hY, -, -, hout, -⟩ := h
  rw [← hout j ξ a x hp]
  exact Finset.single_le_sum (f := fun b => Y j ξ a x b) (fun b _ => hY _ _ _ _ _)
    (Finset.mem_univ b)

theorem Dm_sum (h : CFeas R val W Y) (j ξ a x) (hp : parentNode R ξ = j) :
    ∑ x', Dm R Y j ξ a x x' = W j ξ.castSucc a x := by
  obtain ⟨-, -, hY, -, -, hout, -, -, hovf, -⟩ := h
  unfold Dm
  rw [Finset.sum_comm, ← hout j ξ a x hp]
  apply Finset.sum_congr rfl
  intro b _
  rw [sum_ite_val]
  split_ifs with hv
  · exact (hovf j ξ a x b hp hv).symm
  · rfl

theorem ptrans_nonneg (h : CFeas R val W Y) (j a ξ x x') : 0 ≤ ptrans R W Y j a ξ x x' := by
  unfold ptrans
  split_ifs with h1
  · exact div_nonneg (Dm_nonneg h _ _ _ _ _) (le_of_lt h1.2)
  · exact zero_le_one
  · exact le_refl 0

theorem ptrans_sum (h : CFeas R val W Y) (j a ξ x) : ∑ x', ptrans R W Y j a ξ x x' = 1 := by
  unfold ptrans
  by_cases h1 : parentNode R ξ = j ∧ 0 < W j ξ.castSucc a x
  · simp only [if_pos h1]
    rw [← Finset.sum_div, Dm_sum h j ξ a x h1.1, div_self (ne_of_gt h1.2)]
  · simp only [if_neg h1]
    simp

theorem pT_nonneg (h : CFeas R val W Y) (j a k x x') : 0 ≤ pT R W Y j a k x x' := by
  unfold pT
  split_ifs
  · exact zero_le_one
  · exact le_refl _
  · exact ptrans_nonneg h _ _ _ _ _

theorem pT_sum (h : CFeas R val W Y) (j a k x) : ∑ x', pT R W Y j a k x x' = 1 := by
  unfold pT
  split_ifs
  · simp
  · exact ptrans_sum h _ _ _ _

theorem Q_nonneg (h : CFeas R val W Y) (j a c) : 0 ≤ Q R W Y j a c := by
  unfold Q weight
  exact Finset.prod_nonneg (fun k _ => pT_nonneg h _ _ _ _ _)

theorem Q_sum (h : CFeas R val W Y) (j a) : ∑ c, Q R W Y j a c = 1 :=
  weight_sum (ppar R.n) (ppar_wf R.n) _ (pT_sum h j a) 0

theorem ppar_zero (n : ℕ) : ppar n 0 = none := by simp [ppar]

theorem ppar_succ {n : ℕ} (ξ : Fin n) : ppar n ξ.succ = some ξ.castSucc := by
  simp [ppar, Fin.ext_iff]

theorem pv_succ {n : ℕ} {M : Type} (s : Fin (n + 1) → M) (r : M) (ξ : Fin n) :
    pv (ppar n) s r ξ.succ = s ξ.castSucc := by
  unfold pv; rw [ppar_succ]

theorem pT_succ (j a) (ξ : Fin R.n) (x x') :
    pT R W Y j a ξ.succ x x' = ptrans R W Y j a ξ x x' := by
  unfold pT
  rw [dif_neg (by simp)]
  congr 1

theorem pT_zero (j a x x') : pT R W Y j a 0 x x' = if x' = 0 then 1 else 0 := by
  unfold pT; simp

/-- Ancestors of `ξ.succ` in the path. -/
def pre {n : ℕ} (k : ℕ) : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => i.val ≤ k)

theorem pre_anc (n k : ℕ) : AncClosed (ppar n) (pre (n := n) k) := by
  intro ξ hξ p hp
  simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
  unfold ppar at hp
  split_ifs at hp with h0
  cases hp
  simp only
  omega

/-- Pair marginal of the chain. -/
theorem chain_pair (h : CFeas R val W Y) (j a) (ξ : Fin R.n) (x x' : Fin (R.n + 1)) :
    ∑ c, Q R W Y j a c * ((if c ξ.castSucc = x then 1 else 0) * (if c ξ.succ = x' then 1 else 0)) =
      (∑ c, Q R W Y j a c * (if c ξ.castSucc = x then 1 else 0)) * ptrans R W Y j a ξ x x' := by
  have hOSL := OSL (ppar R.n) (ppar_wf R.n) (pT R W Y j a) (pT_sum h j a) 0
    (pre ξ.val) (pre_anc _ _) ξ.succ (by simp [pre]) (by
      intro p hp; rw [ppar_succ] at hp; cases hp; simp [pre])
    (fun c => if c ξ.castSucc = x then 1 else 0) (by
      intro s s' hss
      rw [hss ξ.castSucc (by simp [pre])])
    (fun m => if m = x' then 1 else 0)
  unfold Q
  simp only [mul_assoc] at hOSL ⊢
  rw [hOSL, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [pv_succ]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs with hc
  · rw [hc, pT_succ, one_mul]
  · simp

theorem chain_zero (h : CFeas R val W Y) (j a) (x : Fin (R.n + 1)) :
    ∑ c, Q R W Y j a c * (if c 0 = x then 1 else 0) = if x = 0 then 1 else 0 := by
  have hOSL := OSL (ppar R.n) (ppar_wf R.n) (pT R W Y j a) (pT_sum h j a) 0
    ∅ (by intro ξ hξ; simp at hξ) 0 (by simp) (by intro p hp; rw [ppar_zero] at hp; cases hp)
    (fun _ => 1) (by intro s s' _; rfl) (fun m => if m = x then 1 else 0)
  unfold Q
  simp only [mul_one] at hOSL
  rw [hOSL]
  have e : ∀ c : Fin (R.n + 1) → Fin (R.n + 1),
      ∑ m, pT R W Y j a 0 (pv (ppar R.n) c 0 0) m * (if m = x then 1 else 0) =
        if x = 0 then 1 else 0 := by
    intro c
    simp only [pT_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [e, ← Finset.sum_mul]
  rw [weight_sum (ppar R.n) (ppar_wf R.n) _ (pT_sum h j a) 0, one_mul]

theorem W_step (h : CFeas R val W Y) (j a) (ξ : Fin R.n) (x' : Fin (R.n + 1)) :
    ∑ x, W j ξ.castSucc a x * ptrans R W Y j a ξ x x' = W j ξ.succ a x' := by
  have hW := h.2.1
  have hskip := h.2.2.2.2.2.2.1
  have hinn := h.2.2.2.2.2.2.2.1
  by_cases hp : parentNode R ξ = j
  · rw [hinn j ξ a x' hp]
    apply Finset.sum_congr rfl
    intro x _
    show _ = Dm R Y j ξ a x x'
    unfold ptrans
    by_cases hw : 0 < W j ξ.castSucc a x
    · rw [if_pos ⟨hp, hw⟩]
      field_simp
    · rw [if_neg (fun hh => hw hh.2)]
      have h0 : W j ξ.castSucc a x = 0 := le_antisymm (not_lt.mp hw) (hW _ _ _ _)
      rw [h0, zero_mul]
      have := Dm_le h j ξ a x x' hp
      rw [h0] at this
      linarith [Dm_nonneg h j ξ a x x']
  · rw [hskip j ξ a x' hp]
    unfold ptrans
    simp only [hp, false_and, if_false, mul_ite, mul_one, mul_zero]
    simp [eq_comm]

/-- Chain marginal: `W j 0 a 0 · P(c_k = x) = W j k a x`. -/
theorem chain_marg (h : CFeas R val W Y) (j a) (k : Fin (R.n + 1)) (x : Fin (R.n + 1)) :
    W j 0 a 0 * ∑ c, Q R W Y j a c * (if c k = x then 1 else 0) = W j k a x := by
  induction k using Fin.induction generalizing x with
  | zero =>
    rw [chain_zero h]
    obtain ⟨-, -, -, hstart, -⟩ := h
    split_ifs with hx
    · rw [hx, mul_one]
    · rw [mul_zero, hstart j a x hx]
  | succ ξ ih =>
    have e : ∀ c : Fin (R.n + 1) → Fin (R.n + 1), (if c ξ.succ = x then (1 : ℝ) else 0) =
        ∑ y, (if c ξ.castSucc = y then 1 else 0) * (if c ξ.succ = x then 1 else 0) := by
      intro c
      rw [← Finset.sum_mul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, one_mul]
    rw [Finset.sum_congr rfl (fun c _ => by rw [e c]), ← W_step h j a ξ x]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.mul_sum, chain_pair h, ← mul_assoc, ih]

theorem K_nonneg (h : CFeas R val W Y) (j a ξ x x' b) : 0 ≤ K R Y j a ξ x x' b := by
  have hY := h.2.2.1
  unfold K
  split_ifs with h1
  · exact div_nonneg (hY _ _ _ _ _) (le_of_lt h1)
  · exact div_nonneg (le_refl _) (le_of_lt h1)
  · exact zero_le_one
  · exact le_refl _

theorem K_sum (h : CFeas R val W Y) (j a ξ x x') : ∑ b, K R Y j a ξ x x' b = 1 := by
  unfold K
  split_ifs with h1
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt h1)
  · simp

/-- The chain-kernel lemma. -/
theorem chain_K (h : CFeas R val W Y) (j a) (ξ : Fin R.n) (hp : parentNode R ξ = j) (b : St R.n) :
    W j 0 a 0 * ∑ c, Q R W Y j a c * K R Y j a ξ (c ξ.castSucc) (c ξ.succ) b =
      ∑ x, Y j ξ a x b := by
  have hW := h.2.1
  have hY := h.2.2.1
  have hovf := h.2.2.2.2.2.2.2.2.1
  have e : ∀ c : Fin (R.n + 1) → Fin (R.n + 1), K R Y j a ξ (c ξ.castSucc) (c ξ.succ) b =
      ∑ x, ∑ x', ((if c ξ.castSucc = x then 1 else 0) * (if c ξ.succ = x' then 1 else 0)) *
        K R Y j a ξ x x' b := by
    intro c
    rw [Finset.sum_eq_single (c ξ.castSucc)]
    · rw [Finset.sum_eq_single (c ξ.succ)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  have e2 : ∀ x x', ∑ c, Q R W Y j a c * (((if c ξ.castSucc = x then 1 else 0) *
      (if c ξ.succ = x' then 1 else 0)) * K R Y j a ξ x x' b) =
      (∑ c, Q R W Y j a c * (if c ξ.castSucc = x then 1 else 0)) *
        ptrans R W Y j a ξ x x' * K R Y j a ξ x x' b := by
    intro x x'
    rw [← chain_pair h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _; ring
  have e3 : ∀ x x', W j 0 a 0 * ((∑ c, Q R W Y j a c * (if c ξ.castSucc = x then 1 else 0)) *
      ptrans R W Y j a ξ x x' * K R Y j a ξ x x' b) =
      W j ξ.castSucc a x * ptrans R W Y j a ξ x x' * K R Y j a ξ x x' b := by
    intro x x'
    rw [← chain_marg h j a ξ.castSucc x]; ring
  have step1 : W j 0 a 0 * ∑ c, Q R W Y j a c * K R Y j a ξ (c ξ.castSucc) (c ξ.succ) b =
      ∑ x, ∑ x', W j ξ.castSucc a x * ptrans R W Y j a ξ x x' * K R Y j a ξ x x' b := by
    rw [Finset.sum_congr rfl (fun c _ => by rw [e c])]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x' _
    rw [← e3, ← e2, Finset.mul_sum]
  rw [step1]
  apply Finset.sum_congr rfl
  intro x _
  have e4 : ∀ x', W j ξ.castSucc a x * ptrans R W Y j a ξ x x' * K R Y j a ξ x x' b =
      if x.val + beta R ξ b = x'.val then Y j ξ a x b else 0 := by
    intro x'
    by_cases hw : 0 < W j ξ.castSucc a x
    · unfold ptrans
      rw [if_pos ⟨hp, hw⟩]
      have hD : W j ξ.castSucc a x * (Dm R Y j ξ a x x' / W j ξ.castSucc a x) =
          Dm R Y j ξ a x x' := by field_simp
      rw [hD]
      unfold K
      by_cases hd : 0 < Dm R Y j ξ a x x'
      · rw [if_pos hd]; field_simp
      · rw [if_neg hd]
        have hd0 : Dm R Y j ξ a x x' = 0 := le_antisymm (not_lt.mp hd) (Dm_nonneg h _ _ _ _ _)
        rw [hd0, zero_mul]
        split_ifs with hb
        · have : Y j ξ a x b ≤ Dm R Y j ξ a x x' := by
            unfold Dm
            have := Finset.single_le_sum (f := fun b' => if x.val + beta R ξ b' = x'.val then
              Y j ξ a x b' else 0) (fun b' _ => by split_ifs; exact hY _ _ _ _ _; exact le_refl _)
              (Finset.mem_univ b)
            simpa [hb] using this
          linarith [hY j ξ a x b]
        · rfl
    · have h0 : W j ξ.castSucc a x = 0 := le_antisymm (not_lt.mp hw) (hW _ _ _ _)
      have hy0 : Y j ξ a x b = 0 :=
        le_antisymm (h0 ▸ Y_le h j ξ a x b hp) (hY _ _ _ _ _)
      rw [h0, hy0]; simp
  simp only [e4]
  rw [sum_ite_val]
  split_ifs with hv
  · exact (hovf j ξ a x b hp hv).symm
  · rfl

end FPCS

open Classical
open ForestPersuasion.Symmetric ForestPersuasion.Compact

namespace FPCS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {R : RawInstance} {val : ℝ} {W : Wt R} {Y : Yt R}

theorem cf_W (h : CFeas R val W Y) : ∀ j ξ a c, 0 ≤ W j ξ a c := h.2.1
theorem cf_Y (h : CFeas R val W Y) : ∀ j ξ a c b, 0 ≤ Y j ξ a c b := h.2.2.1
theorem cf_finish (h : CFeas R val W Y) :
    ∀ j a c, W j (Fin.last R.n) a c = if c = a.2 then W j 0 a 0 else 0 := h.2.2.2.2.1
theorem cf_skip (h : CFeas R val W Y) :
    ∀ j ξ a c, parentNode R ξ ≠ j → W j ξ.succ a c = W j ξ.castSucc a c := h.2.2.2.2.2.2.1
theorem cf_inn (h : CFeas R val W Y) : ∀ j ξ a c', parentNode R ξ = j →
    W j ξ.succ a c' = ∑ c, ∑ b, if c.val + beta R ξ b = c'.val then Y j ξ a c b else 0 :=
  h.2.2.2.2.2.2.2.1
theorem cf_law (h : CFeas R val W Y) :
    ∀ ξ b, W ξ.castSucc 0 b 0 = ∑ a, ∑ c, Y (parentNode R ξ) ξ a c b := h.2.2.2.2.2.2.2.2.2.1
theorem cf_mart (h : CFeas R val W Y) :
    ∀ ξ b, ∑ a, ∑ c, (tau R a.1 - tau R b.1) * Y (parentNode R ξ) ξ a c b = 0 :=
  h.2.2.2.2.2.2.2.2.2.2.1
theorem cf_grid (h : CFeas R val W Y) :
    ∀ a : St R.n, 2 ≤ a.1.val → W (Fin.last R.n) 0 a 0 = 0 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem cf_h1 (h : CFeas R val W Y) :
    ∑ κ, W (Fin.last R.n) 0 (1, κ) 0 = (R.prior : ℝ) := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cf_h0 (h : CFeas R val W Y) :
    ∑ κ, W (Fin.last R.n) 0 (0, κ) 0 = 1 - (R.prior : ℝ) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cf_obj (h : CFeas R val W Y) :
    val = ∑ a : St R.n, ((R.senderUtility a.2 : ℚ) : ℝ) * W (Fin.last R.n) 0 a 0 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem factor_pos {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : 0 < ∏ i, f i) (i : ι) : 0 < f i := by
  rcases (hf i).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h1.symm] at h
    exact lt_irrefl _ h

theorem chain_supp (h : CFeas R val W Y) (j a) (c : Fin (R.n + 1) → Fin (R.n + 1))
    (hW0 : 0 < W j 0 a 0) (hQ : 0 < Q R W Y j a c) :
    c 0 = 0 ∧ c (Fin.last R.n) = a.2 ∧
    (∀ ξ : Fin R.n, parentNode R ξ ≠ j → c ξ.succ = c ξ.castSucc) ∧
    (∀ ξ : Fin R.n, parentNode R ξ = j → 0 < Dm R Y j ξ a (c ξ.castSucc) (c ξ.succ)) := by
  have hfac := factor_pos _ (fun k => pT_nonneg h j a k _ _) hQ
  have hc0 : c 0 = 0 := by
    have := hfac 0
    rw [pT_zero] at this
    split_ifs at this with hh
    · exact hh
    · exact absurd this (lt_irrefl _)
  have hstep : ∀ ξ : Fin R.n, 0 < ptrans R W Y j a ξ (c ξ.castSucc) (c ξ.succ) := by
    intro ξ
    have := hfac ξ.succ
    rwa [pv_succ, pT_succ] at this
  have hinn := cf_inn h
  have hskip := cf_skip h
  have hY := cf_Y h
  have hWpos : ∀ k, 0 < W j k a (c k) := by
    intro k
    induction k using Fin.induction with
    | zero => rw [hc0]; exact hW0
    | succ ξ ih =>
      have hs := hstep ξ
      by_cases hp : parentNode R ξ = j
      · unfold ptrans at hs
        rw [if_pos ⟨hp, ih⟩] at hs
        have hD : 0 < Dm R Y j ξ a (c ξ.castSucc) (c ξ.succ) := by
          have := mul_pos hs ih
          rwa [div_mul_cancel₀ _ (ne_of_gt ih)] at this
        rw [hinn j ξ a _ hp]
        refine lt_of_lt_of_le hD ?_
        exact Finset.single_le_sum (f := fun x => ∑ b, if x.val + beta R ξ b = (c ξ.succ).val
            then Y j ξ a x b else 0)
          (fun x _ => Finset.sum_nonneg (fun b _ => by
            split_ifs
            · exact hY _ _ _ _ _
            · exact le_refl _)) (Finset.mem_univ (c ξ.castSucc))
      · unfold ptrans at hs
        rw [if_neg (fun hh => hp hh.1)] at hs
        split_ifs at hs with he
        · rw [he, hskip j ξ a _ hp]; exact ih
        · exact absurd hs (lt_irrefl _)
  refine ⟨hc0, ?_, ?_, ?_⟩
  · have := hWpos (Fin.last R.n)
    rw [cf_finish h j a] at this
    split_ifs at this with hh
    · exact hh
    · exact absurd this (lt_irrefl _)
  · intro ξ hp
    have hs := hstep ξ
    unfold ptrans at hs
    rw [if_neg (fun hh => hp hh.1)] at hs
    split_ifs at hs with he
    · exact he
    · exact absurd hs (lt_irrefl _)
  · intro ξ hp
    have hs := hstep ξ
    have ih := hWpos ξ.castSucc
    unfold ptrans at hs
    rw [if_pos ⟨hp, ih⟩] at hs
    have := mul_pos hs ih
    rwa [div_mul_cancel₀ _ (ne_of_gt ih)] at this

theorem telescope {n : ℕ} (f : Fin (n + 1) → ℕ) (g : Fin n → ℕ)
    (h : ∀ ξ : Fin n, f ξ.succ = f ξ.castSucc + g ξ) :
    f (Fin.last n) = f 0 + ∑ ξ, g ξ := by
  have key : ∀ k : Fin (n + 1),
      f k = f 0 + ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n => ξ.val < k.val), g ξ := by
    intro k
    induction k using Fin.induction with
    | zero => simp
    | succ ξ ih =>
      rw [h, ih]
      have : Finset.univ.filter (fun η : Fin n => η.val < ξ.succ.val) =
          insert ξ (Finset.univ.filter (fun η : Fin n => η.val < ξ.castSucc.val)) := by
        ext η
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      rw [this, Finset.sum_insert (by simp)]
      ring
  rw [key]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext η
  simp

/-! ## The receiver tree -/

abbrev Sig (n : ℕ) := St n × (Fin (n + 1) → Fin (n + 1))

noncomputable def TT (R : RawInstance) (W : Wt R) (Y : Yt R) (ξ : Fin R.n) (p s : Sig R.n) : ℝ :=
  K R Y (parentNode R ξ) p.1 ξ (p.2 ξ.castSucc) (p.2 ξ.succ) s.1 * Q R W Y ξ.castSucc s.1 s.2

theorem TT_nonneg (h : CFeas R val W Y) (ξ p s) : 0 ≤ TT R W Y ξ p s :=
  mul_nonneg (K_nonneg h _ _ _ _ _ _) (Q_nonneg h _ _ _)

theorem TT_sum (h : CFeas R val W Y) (ξ p) : ∑ s, TT R W Y ξ p s = 1 := by
  unfold TT
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_congr rfl (fun b _ => by rw [← Finset.mul_sum, Q_sum h, mul_one])]
  exact K_sum h _ _ _ _ _

noncomputable def muW (R : RawInstance) (w : Bool) : ℝ :=
  if w then (R.prior : ℝ) else 1 - (R.prior : ℝ)

def gW (n : ℕ) (w : Bool) : Fin (n + 2) := if w then 1 else 0

noncomputable def MixN (R : RawInstance) (W : Wt R) (Y : Yt R) (j : Fin (R.n + 1))
    (m : Sig R.n) : ℝ :=
  W j 0 m.1 0 * Q R W Y j m.1 m.2

noncomputable def rho (R : RawInstance) (W : Wt R) (Y : Yt R) (w : Bool) (r : Sig R.n) : ℝ :=
  (if r.1.1 = gW R.n w then MixN R W Y (Fin.last R.n) r else 0) / muW R w

theorem MixN_nonneg (h : CFeas R val W Y) (j m) : 0 ≤ MixN R W Y j m :=
  mul_nonneg (cf_W h _ _ _ _) (Q_nonneg h _ _ _)

theorem muW_pos (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (w : Bool) :
    0 < muW R w := by
  unfold muW; split_ifs <;> linarith

theorem rho_nonneg (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1)
    (w r) : 0 ≤ rho R W Y w r := by
  unfold rho
  apply div_nonneg _ (le_of_lt (muW_pos hp0 hp1 w))
  split_ifs
  · exact MixN_nonneg h _ _
  · exact le_refl _

theorem rho_mul (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (w r) :
    muW R w * rho R W Y w r = if r.1.1 = gW R.n w then MixN R W Y (Fin.last R.n) r else 0 := by
  unfold rho
  field_simp [ne_of_gt (muW_pos hp0 hp1 w)]

theorem sum_state_ite (g : Fin (R.n + 2)) (F : St R.n → ℝ) :
    ∑ a : St R.n, (if a.1 = g then F a else 0) = ∑ κ, F (g, κ) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'
    apply Finset.sum_eq_zero
    intro κ _
    simp [hg']
  · simp

theorem rho_sum (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1)
    (w : Bool) : ∑ r, rho R W Y w r = 1 := by
  unfold rho
  rw [← Finset.sum_div]
  have e : ∑ r : Sig R.n, (if r.1.1 = gW R.n w then MixN R W Y (Fin.last R.n) r else 0) =
      ∑ a : St R.n, (if a.1 = gW R.n w then W (Fin.last R.n) 0 a 0 else 0) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs
    · unfold MixN; simp only; rw [← Finset.mul_sum, Q_sum h, mul_one]
    · simp
  rw [e, sum_state_ite]
  have hmu := muW_pos hp0 hp1 w
  cases w
  · have : ∑ κ, W (Fin.last R.n) 0 (gW R.n false, κ) 0 = muW R false := cf_h0 h
    rw [this, div_self (ne_of_gt hmu)]
  · have : ∑ κ, W (Fin.last R.n) 0 (gW R.n true, κ) 0 = muW R true := cf_h1 h
    rw [this, div_self (ne_of_gt hmu)]

theorem tau_zero : tau R 0 = 0 := by simp [tau]
theorem tau_one : tau R 1 = 1 := by simp [tau]

theorem grid_cases (g : Fin (R.n + 2)) (h0 : g ≠ 0) (h1 : g ≠ 1) : 2 ≤ g.val := by
  have a0 : g.val ≠ 0 := fun hh => h0 (Fin.ext (by simpa using hh))
  have a1 : g.val ≠ 1 := fun hh => h1 (Fin.ext (by simpa using hh))
  omega

theorem MixN_root_zero (h : CFeas R val W Y) (r : Sig R.n) (h0 : r.1.1 ≠ 0) (h1 : r.1.1 ≠ 1) :
    MixN R W Y (Fin.last R.n) r = 0 := by
  unfold MixN
  rw [cf_grid h r.1 (grid_cases _ h0 h1), zero_mul]

theorem one_ne_zero' : (1 : Fin (R.n + 2)) ≠ 0 := by
  intro hh
  have := congrArg Fin.val hh
  simp at this

theorem rho_mix (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (r) :
    muW R true * rho R W Y true r + muW R false * rho R W Y false r =
      MixN R W Y (Fin.last R.n) r := by
  rw [rho_mul hp0 hp1, rho_mul hp0 hp1]
  simp only [gW, if_true, Bool.false_eq_true, if_false]
  by_cases h1 : r.1.1 = 1
  · rw [if_pos h1, if_neg (by rw [h1]; exact one_ne_zero'), add_zero]
  · by_cases h0 : r.1.1 = 0
    · rw [if_neg h1, if_pos h0, zero_add]
    · rw [if_neg h1, if_neg h0, MixN_root_zero h r h0 h1, add_zero]

theorem rho_tau (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (r) :
    muW R true * rho R W Y true r = tau R r.1.1 * MixN R W Y (Fin.last R.n) r := by
  rw [rho_mul hp0 hp1]
  simp only [gW, if_true]
  by_cases h1 : r.1.1 = 1
  · rw [if_pos h1, h1, tau_one, one_mul]
  · by_cases h0 : r.1.1 = 0
    · rw [if_neg h1, h0, tau_zero, zero_mul]
    · rw [if_neg h1, MixN_root_zero h r h0 h1, mul_zero]

/-! ## Node functions -/

noncomputable def nodeF {α : Type} (n : ℕ) (L : Fin n → α) (Lr : α) (j : Fin (n + 1)) : α :=
  if hj : j.val < n then L ⟨j.val, hj⟩ else Lr

theorem nodeF_cs {α : Type} {n : ℕ} (L : Fin n → α) (Lr : α) (ξ : Fin n) :
    nodeF n L Lr ξ.castSucc = L ξ := by
  simp [nodeF]

theorem nodeF_last {α : Type} {n : ℕ} (L : Fin n → α) (Lr : α) :
    nodeF n L Lr (Fin.last n) = Lr := by
  simp [nodeF]

theorem parentNode_none {ξ : Fin R.n} (hp : R.parent ξ = none) :
    parentNode R ξ = Fin.last R.n := by
  unfold parentNode; rw [hp]

theorem parentNode_some {ξ p : Fin R.n} (hp : R.parent ξ = some p) :
    parentNode R ξ = p.castSucc := by
  unfold parentNode; rw [hp]

theorem pv_nodeF {M : Type} (s : Fin R.n → M) (r : M) (ξ : Fin R.n) :
    pv R.parent s r ξ = nodeF R.n s r (parentNode R ξ) := by
  unfold pv
  cases hp : R.parent ξ with
  | none => rw [parentNode_none hp, nodeF_last]
  | some p => rw [parentNode_some hp, nodeF_cs]

/-- Generic propagation of a node law down the tree. -/
theorem good_gen (h : CFeas R val W Y) (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (φ : Fin (R.n + 2) → ℝ)
    (hφ : ∀ ξ b, ∑ a, ∑ x, φ a.1 * Y (parentNode R ξ) ξ a x b =
      φ b.1 * ∑ a, ∑ x, Y (parentNode R ξ) ξ a x b)
    (L : Fin R.n → Sig R.n → ℝ) (Lr : Sig R.n → ℝ)
    (hr : ∀ m, Lr m = φ m.1.1 * MixN R W Y (Fin.last R.n) m)
    (hrec : ∀ i m, L i m = ∑ m', nodeF R.n L Lr (parentNode R i) m' * TT R W Y i m' m) :
    ∀ i m, L i m = φ m.1.1 * MixN R W Y i.castSucc m := by
  intro i
  induction i using hwf.induction with
  | _ i ih =>
  intro m
  have hpar : ∀ m', nodeF R.n L Lr (parentNode R i) m' =
      φ m'.1.1 * MixN R W Y (parentNode R i) m' := by
    intro m'
    cases hp : R.parent i with
    | none => rw [parentNode_none hp, nodeF_last]; exact hr m'
    | some p => rw [parentNode_some hp, nodeF_cs]; exact ih p hp m'
  rw [hrec i m, Finset.sum_congr rfl (fun m' _ => by rw [hpar m'])]
  have e1 : ∀ m' : Sig R.n, φ m'.1.1 * MixN R W Y (parentNode R i) m' * TT R W Y i m' m =
      Q R W Y i.castSucc m.1 m.2 * (φ m'.1.1 * (W (parentNode R i) 0 m'.1 0 *
        (Q R W Y (parentNode R i) m'.1 m'.2 *
          K R Y (parentNode R i) m'.1 i (m'.2 i.castSucc) (m'.2 i.succ) m.1))) := by
    intro m'; unfold MixN TT; ring
  rw [Finset.sum_congr rfl (fun m' _ => e1 m'), ← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_congr rfl (fun a' _ => by rw [← Finset.mul_sum, ← Finset.mul_sum])]
  rw [Finset.sum_congr rfl (fun a' _ => by rw [chain_K h _ a' i rfl m.1])]
  have e2 : ∑ a', φ a'.1 * ∑ x, Y (parentNode R i) i a' x m.1 =
      ∑ a', ∑ x, φ a'.1 * Y (parentNode R i) i a' x m.1 :=
    Finset.sum_congr rfl (fun a' _ => Finset.mul_sum _ _ _)
  rw [e2, hφ i m.1, ← cf_law h i m.1]
  unfold MixN; ring

/-! ## The scheme weights -/

noncomputable def wt (R : RawInstance) (W : Wt R) (Y : Yt R) (w : Bool)
    (s : Fin R.n → Sig R.n) : ℝ :=
  ∑ r, rho R W Y w r * weight R.parent (TT R W Y) r s

noncomputable def Pw (R : RawInstance) (W : Wt R) (Y : Yt R) (w : Bool) (i : Fin R.n)
    (m : Sig R.n) : ℝ :=
  ∑ s, wt R W Y w s * (if s i = m then 1 else 0)

theorem weight_nonneg (h : CFeas R val W Y) (r s) : 0 ≤ weight R.parent (TT R W Y) r s :=
  Finset.prod_nonneg (fun ξ _ => TT_nonneg h _ _ _)

theorem wt_nonneg (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1)
    (w s) : 0 ≤ wt R W Y w s :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (rho_nonneg h hp0 hp1 w r) (weight_nonneg h r s))

theorem wt_sum (h : CFeas R val W Y) (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (w) : ∑ s, wt R W Y w s = 1 := by
  unfold wt
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun r _ => by
    rw [← Finset.mul_sum, weight_sum R.parent hwf _ (TT_sum h) r, mul_one])]
  exact rho_sum h hp0 hp1 w

theorem Pw_nonneg (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1)
    (w i m) : 0 ≤ Pw R W Y w i m :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (wt_nonneg h hp0 hp1 w s) (by split_ifs <;> norm_num))

/-! ## Descendants -/

theorem mem_desc (i j : Fin R.n) :
    j ∈ R.model.hierarchy.descendants i ↔
      Relation.ReflTransGen (fun j i : Fin R.n => R.parent i = some j) i j := by
  unfold Hierarchy.descendants
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem no_cycle (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j)) {p i : Fin R.n}
    (hp : R.parent i = some p)
    (hr : Relation.ReflTransGen (fun j i : Fin R.n => R.parent i = some j) i p) : False :=
  (WellFounded.irrefl hwf.transGen).irrefl p (Relation.TransGen.head' hp hr)

theorem compl_desc_anc (i : Fin R.n) :
    AncClosed R.parent (Finset.univ \ R.model.hierarchy.descendants i) := by
  intro ξ hξ p hp
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_desc] at hξ ⊢
  intro hpd
  exact hξ (Relation.ReflTransGen.tail hpd hp)

theorem Pw_rec (h : CFeas R val W Y) (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (w i m) :
    Pw R W Y w i m = ∑ m', nodeF R.n (Pw R W Y w) (rho R W Y w) (parentNode R i) m' *
      TT R W Y i m' m := by
  have hOSL : ∀ r, ∑ s, weight R.parent (TT R W Y) r s * 1 * (if s i = m then (1 : ℝ) else 0) =
      ∑ s, weight R.parent (TT R W Y) r s * 1 *
        ∑ m'', TT R W Y i (pv R.parent s r i) m'' * (if m'' = m then 1 else 0) := by
    intro r
    exact OSL R.parent hwf (TT R W Y) (TT_sum h) r _ (compl_desc_anc i) i
      (by simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_desc, not_not]
          exact Relation.ReflTransGen.refl) (by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_desc]
        intro hr
        exact no_cycle hwf hp hr)
      (fun _ => 1) (fun _ _ _ => rfl) (fun m'' => if m'' = m then 1 else 0)
  have e0 : Pw R W Y w i m = ∑ r, rho R W Y w r *
      ∑ s, weight R.parent (TT R W Y) r s * TT R W Y i (pv R.parent s r i) m := by
    unfold Pw wt
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    have := hOSL r
    simp only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> ring
  rw [e0]
  cases hp : R.parent i with
  | none =>
    rw [parentNode_none hp]
    apply Finset.sum_congr rfl
    intro r _
    rw [nodeF_last]
    have : ∀ s : Fin R.n → Sig R.n, pv R.parent s r i = r := by
      intro s; unfold pv; rw [hp]
    simp only [this]
    rw [← Finset.sum_mul, weight_sum R.parent hwf _ (TT_sum h) r, one_mul]
  | some p =>
    rw [parentNode_some hp]
    simp only [nodeF_cs]
    have hpv : ∀ (r : Sig R.n) (s : Fin R.n → Sig R.n), pv R.parent s r i = s p := by
      intro r s; unfold pv; rw [hp]
    have e3 : ∀ m', Pw R W Y w p m' * TT R W Y i m' m =
        ∑ s, wt R W Y w s * ((if s p = m' then 1 else 0) * TT R W Y i m' m) := by
      intro m'; unfold Pw; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; ring
    rw [Finset.sum_congr rfl (fun m' _ => e3 m'), Finset.sum_comm]
    have e4 : ∀ s : Fin R.n → Sig R.n,
        ∑ m', wt R W Y w s * ((if s p = m' then 1 else 0) * TT R W Y i m' m) =
          wt R W Y w s * TT R W Y i (s p) m := by
      intro s; rw [← Finset.mul_sum]; congr 1; simp
    rw [Finset.sum_congr rfl (fun s _ => e4 s)]
    unfold wt
    simp only [Finset.sum_mul, Finset.mul_sum, hpv]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro s _; ring

end FPCS

open Classical
open ForestPersuasion.Symmetric ForestPersuasion.Compact

namespace FPCS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {R : RawInstance} {val : ℝ} {W : Wt R} {Y : Yt R}

theorem pos_both {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a * b) : 0 < a ∧ 0 < b := by
  constructor
  · rcases ha.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at h; exact absurd h (lt_irrefl _)
  · rcases hb.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at h; exact absurd h (lt_irrefl _)

theorem nodeF_lin {n : ℕ} {β : Type} (c1 c2 : ℝ) (L1 L2 : Fin n → β → ℝ) (Lr1 Lr2 : β → ℝ)
    (j : Fin (n + 1)) (m : β) :
    nodeF n (fun i m => c1 * L1 i m + c2 * L2 i m) (fun m => c1 * Lr1 m + c2 * Lr2 m) j m =
      c1 * nodeF n L1 Lr1 j m + c2 * nodeF n L2 Lr2 j m := by
  unfold nodeF; split_ifs <;> rfl

theorem nodeF_smul {n : ℕ} {β : Type} (c : ℝ) (L : Fin n → β → ℝ) (Lr : β → ℝ)
    (j : Fin (n + 1)) (m : β) :
    nodeF n (fun i m => c * L i m) (fun m => c * Lr m) j m = c * nodeF n L Lr j m := by
  unfold nodeF; split_ifs <;> rfl

theorem Pw_tau (h : CFeas R val W Y) (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (i m) :
    muW R true * Pw R W Y true i m = tau R m.1.1 * MixN R W Y i.castSucc m := by
  have hφ : ∀ ξ b, ∑ a, ∑ x, tau R a.1 * Y (parentNode R ξ) ξ a x b =
      tau R b.1 * ∑ a, ∑ x, Y (parentNode R ξ) ξ a x b := by
    intro ξ b
    have hm := cf_mart h ξ b
    have e : ∀ a : St R.n, ∑ x, (tau R a.1 - tau R b.1) * Y (parentNode R ξ) ξ a x b =
        ∑ x, tau R a.1 * Y (parentNode R ξ) ξ a x b - tau R b.1 * ∑ x, Y (parentNode R ξ) ξ a x b := by
      intro a; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _; ring
    rw [Finset.sum_congr rfl (fun a _ => e a), Finset.sum_sub_distrib] at hm
    rw [Finset.mul_sum]; linarith
  exact good_gen h hwf (tau R) hφ (fun i m => muW R true * Pw R W Y true i m)
    (fun m => muW R true * rho R W Y true m) (fun m => rho_tau h hp0 hp1 m) (by
      intro i m
      simp only [nodeF_smul]
      rw [Pw_rec h hwf, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m' _; ring) i m

theorem Pw_mix (h : CFeas R val W Y) (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1) (i m) :
    muW R true * Pw R W Y true i m + muW R false * Pw R W Y false i m =
      MixN R W Y i.castSucc m := by
  have := good_gen h hwf (fun _ => 1) (by intro ξ b; simp)
    (fun i m => muW R true * Pw R W Y true i m + muW R false * Pw R W Y false i m)
    (fun m => muW R true * rho R W Y true m + muW R false * rho R W Y false m)
    (by intro m; rw [rho_mix h hp0 hp1, one_mul])
    (by
      intro i m
      simp only [nodeF_lin]
      rw [Pw_rec h hwf true, Pw_rec h hwf false, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m' _; ring) i m
  rw [this, one_mul]

/-! ## Factorization of the observation mass -/

noncomputable def Inn (R : RawInstance) (W : Wt R) (Y : Yt R) (i : Fin R.n)
    (s : Fin R.n → Sig R.n) : ℝ :=
  ∏ ξ ∈ (R.model.hierarchy.descendants i).erase i, TT R W Y ξ (pv R.parent s default ξ) (s ξ)

theorem obs_factor (h : CFeas R val W Y)
    (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j)) (w : Bool) (i : Fin R.n)
    (s : Fin R.n → Sig R.n) :
    ∑ s', wt R W Y w s' * (if ∀ j ∈ R.model.hierarchy.descendants i, s' j = s j then 1 else 0) =
      Inn R W Y i s * Pw R W Y w i (s i) := by
  set D := R.model.hierarchy.descendants i with hDdef
  set E := D.erase i with hEdef
  set A : Finset (Fin R.n) := Finset.univ \ E with hAdef
  have hiD : i ∈ D := (mem_desc i i).mpr Relation.ReflTransGen.refl
  have hEpar : ∀ ξ ∈ E, ∃ p, R.parent ξ = some p ∧ p ∈ D := by
    intro ξ hξ
    rw [Finset.mem_erase] at hξ
    rcases Relation.ReflTransGen.cases_tail ((mem_desc i ξ).mp hξ.2) with h1 | ⟨c, hc, hce⟩
    · exact absurd h1 hξ.1
    · exact ⟨c, hce, (mem_desc i c).mpr hc⟩
  have hA : AncClosed R.parent A := by
    intro ξ hξ p hp
    simp only [hAdef, Finset.mem_sdiff, Finset.mem_univ, true_and] at hξ ⊢
    intro hpE
    rw [Finset.mem_erase] at hpE
    have hξD : ξ ∈ D := (mem_desc i ξ).mpr (Relation.ReflTransGen.tail ((mem_desc i p).mp hpE.2) hp)
    have hξi : ξ = i := by
      by_contra hne
      exact hξ (Finset.mem_erase.mpr ⟨hne, hξD⟩)
    subst hξi
    exact no_cycle hwf hp ((mem_desc _ p).mp hpE.2)
  have hiA : i ∈ A := by simp [hAdef, hEdef]
  have hcompl : Finset.univ \ A = E := by
    ext x; simp [hAdef]
  -- inner identity for each root value
  have inner : ∀ r : Sig R.n,
      ∑ s', weight R.parent (TT R W Y) r s' *
        (if ∀ j ∈ D, s' j = s j then 1 else 0) =
      Inn R W Y i s * ∑ s', weight R.parent (TT R W Y) r s' * (if s' i = s i then 1 else 0) := by
    intro r
    let Φ : (Fin R.n → Sig R.n) → ℝ := fun s' =>
      (∏ ξ ∈ A, TT R W Y ξ (pv R.parent s' r ξ) (s' ξ)) * (if s' i = s i then 1 else 0)
    have ha : ∀ s', weight R.parent (TT R W Y) r s' * (if ∀ j ∈ D, s' j = s j then 1 else 0) =
        Inn R W Y i s * (Φ s' * (if Agree E s' s then 1 else 0)) := by
      intro s'
      rw [weight_split R.parent (TT R W Y) r A s', hcompl]
      by_cases hD : ∀ j ∈ D, s' j = s j
      · have hag : Agree E s' s := by
          intro ξ hξ; exact hD ξ (Finset.mem_of_mem_erase hξ)
        have hprod : ∏ ξ ∈ E, TT R W Y ξ (pv R.parent s' r ξ) (s' ξ) = Inn R W Y i s := by
          unfold Inn
          apply Finset.prod_congr rfl
          intro ξ hξ
          obtain ⟨p, hp, hpD⟩ := hEpar ξ hξ
          have e1 : pv R.parent s' r ξ = pv R.parent s default ξ := by
            unfold pv; rw [hp]; exact hD p hpD
          rw [e1, hD ξ (Finset.mem_of_mem_erase hξ)]
        simp only [Φ]
        rw [if_pos hD, if_pos hag, if_pos (hD i hiD), hprod]
        ring
      · rw [if_neg hD, mul_zero]
        by_cases hi : s' i = s i
        · have hnag : ¬ Agree E s' s := by
            intro hag
            apply hD
            intro j hj
            by_cases hji : j = i
            · rw [hji]; exact hi
            · exact hag j (Finset.mem_erase.mpr ⟨hji, hj⟩)
          rw [if_neg hnag]; ring
        · simp only [Φ]; rw [if_neg hi]; ring
    rw [Finset.sum_congr rfl (fun s' _ => ha s'), ← Finset.mul_sum]
    congr 1
    have hcel := CEL A Φ (fun s' => if Agree E s' s then 1 else 0)
      (fun s' => ∏ ξ ∈ Finset.univ \ A, TT R W Y ξ (pv R.parent s' r ξ) (s' ξ))
      (by
        intro s1 s2 hss
        simp only [Φ]
        rw [hss i hiA]
        congr 1
        apply Finset.prod_congr rfl
        intro ξ hξ
        rw [pv_agree R.parent hA hss r hξ, hss ξ hξ])
      (by
        intro t
        have hfi := fiber_indicator A t s
        rw [hcompl] at hfi
        rw [hfi, fiberNorm R.parent hwf (TT R W Y) (TT_sum h) r A hA t])
    rw [hcel]
    apply Finset.sum_congr rfl
    intro s' _
    simp only [Φ]
    rw [weight_split R.parent (TT R W Y) r A s']
    ring
  unfold Pw wt
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have e1 : ∀ s', rho R W Y w r * weight R.parent (TT R W Y) r s' *
      (if ∀ j ∈ D, s' j = s j then 1 else 0) =
      rho R W Y w r * (weight R.parent (TT R W Y) r s' *
        (if ∀ j ∈ D, s' j = s j then 1 else 0)) := fun s' => by ring
  have e2 : ∀ s' : Fin R.n → Sig R.n, rho R W Y w r * weight R.parent (TT R W Y) r s' *
      (if s' i = s i then 1 else 0) =
      rho R W Y w r * (weight R.parent (TT R W Y) r s' * (if s' i = s i then 1 else 0)) :=
    fun s' => by ring
  rw [Finset.sum_congr rfl (fun s' _ => e1 s'), ← Finset.mul_sum, inner r,
    Finset.sum_congr rfl (fun s' _ => e2 s'), ← Finset.mul_sum]
  ring

/-! ## The scheme and its posteriors -/

noncomputable def sch (R : RawInstance) (W : Wt R) (Y : Yt R)
    (hs : ∀ w, ∑ s, ENNReal.ofReal (wt R W Y w s) = 1) : Scheme R.n (Sig R.n) :=
  fun w => PMF.ofFintype (fun s => ENNReal.ofReal (wt R W Y w s)) (hs w)

theorem observe_eq {M : Type} (i : Fin R.n) (s s' : Fin R.n → M) :
    observe R.model i s' = observe R.model i s ↔
      ∀ j ∈ R.model.hierarchy.descendants i, s' j = s j := by
  constructor
  · intro hh j hj
    exact congrFun hh ⟨j, hj⟩
  · intro hh
    funext ⟨j, hj⟩
    exact hh j hj

theorem obsMass_eq (h : CFeas R val W Y) (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1)
    (hs : ∀ w, ∑ s, ENNReal.ofReal (wt R W Y w s) = 1) (w : Bool) (i : Fin R.n)
    (s : Fin R.n → Sig R.n) :
    (observationMass R.model (sch R W Y hs) w i (observe R.model i s)).toReal =
      ∑ s', wt R W Y w s' * (if ∀ j ∈ R.model.hierarchy.descendants i, s' j = s j then 1 else 0) := by
  unfold observationMass
  rw [tsum_fintype]
  refine (congrArg ENNReal.toReal (Finset.sum_congr rfl (g := fun s' => ENNReal.ofReal
    (wt R W Y w s' * (if ∀ j ∈ R.model.hierarchy.descendants i, s' j = s j then 1 else 0)))
    (fun s' _ => ?_))).trans ?_
  · simp only [sch, PMF.ofFintype_apply]
    by_cases hD : ∀ j ∈ R.model.hierarchy.descendants i, s' j = s j
    · rw [if_pos ((observe_eq i s s').mpr hD), if_pos hD, mul_one]
    · rw [if_neg (fun hh => hD ((observe_eq i s s').mp hh)), if_neg hD, mul_zero,
        ENNReal.ofReal_zero]
  rw [← ENNReal.ofReal_sum_of_nonneg, ENNReal.toReal_ofReal]
  · exact Finset.sum_nonneg (fun s' _ => mul_nonneg (wt_nonneg h hp0 hp1 w s')
      (by split_ifs <;> norm_num))
  · intro s' _
    exact mul_nonneg (wt_nonneg h hp0 hp1 w s') (by split_ifs <;> norm_num)

theorem posterior_supp (h : CFeas R val W Y)
    (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (hp0 : 0 < (R.prior : ℝ)) (hp1 : (R.prior : ℝ) < 1)
    (hs : ∀ w, ∑ s, ENNReal.ofReal (wt R W Y w s) = 1) (w : Bool) (s : Fin R.n → Sig R.n)
    (hpos : 0 < wt R W Y w s) (i : Fin R.n) :
    posterior R.model (sch R W Y hs) i s = tau R (s i).1.1 := by
  have hO : ∀ w', (observationMass R.model (sch R W Y hs) w' i (observe R.model i s)).toReal =
      Inn R W Y i s * Pw R W Y w' i (s i) := fun w' =>
    (obsMass_eq h hp0 hp1 hs w' i s).trans (obs_factor h hwf w' i s)
  simp only [posterior, hO]
  have hpr : R.model.prior = (R.prior : ℝ) := rfl
  rw [hpr]
  have ht := Pw_tau h hwf hp0 hp1 i (s i)
  have hm := Pw_mix h hwf hp0 hp1 i (s i)
  simp only [muW, if_true, Bool.false_eq_true, if_false] at ht hm
  have hIn0 : 0 ≤ Inn R W Y i s := Finset.prod_nonneg (fun ξ _ => TT_nonneg h _ _ _)
  have hge : wt R W Y w s ≤ Inn R W Y i s * Pw R W Y w i (s i) := by
    rw [← obs_factor h hwf w i s]
    have := Finset.single_le_sum (f := fun s' => wt R W Y w s' *
      (if ∀ j ∈ R.model.hierarchy.descendants i, s' j = s j then 1 else 0))
      (fun s' _ => mul_nonneg (wt_nonneg h hp0 hp1 w s') (by split_ifs <;> norm_num))
      (Finset.mem_univ s)
    simpa using this
  obtain ⟨hIn, hPw⟩ := pos_both hIn0 (Pw_nonneg h hp0 hp1 w i (s i)) (lt_of_lt_of_le hpos hge)
  have hMix : 0 < MixN R W Y i.castSucc (s i) := by
    rw [← hm]
    have h1 := Pw_nonneg h hp0 hp1 true i (s i)
    have h2 := Pw_nonneg h hp0 hp1 false i (s i)
    cases w
    · have := mul_pos (sub_pos.mpr hp1) hPw
      nlinarith
    · have := mul_pos hp0 hPw
      nlinarith
  rw [show (R.prior : ℝ) * (Inn R W Y i s * Pw R W Y true i (s i)) +
      (1 - (R.prior : ℝ)) * (Inn R W Y i s * Pw R W Y false i (s i)) =
      Inn R W Y i s * MixN R W Y i.castSucc (s i) by rw [← hm]; ring,
    show (R.prior : ℝ) * (Inn R W Y i s * Pw R W Y true i (s i)) =
      Inn R W Y i s * (tau R (s i).1.1 * MixN R W Y i.castSucc (s i)) by rw [← ht]; ring]
  field_simp

theorem adopts_iff (hv : R.model.Valid) (i : Fin R.n) (p : ℝ) :
    adopts R.model i p ↔ (thr R i : ℝ) ≤ p := by
  obtain ⟨-, -, -, hu⟩ := hv
  obtain ⟨ha, hb⟩ := hu i
  unfold adopts thr
  simp only [RawInstance.model] at ha hb ⊢
  push_cast
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro hh <;> linarith

/-! ## Counting adopters on the support -/

noncomputable def Astar (R : RawInstance) (s : Fin R.n → Sig R.n) : Finset (Fin R.n) :=
  Finset.univ.filter (fun i => (thr R i : ℝ) ≤ tau R (s i).1.1)

theorem count_supp (h : CFeas R val W Y)
    (hwf : WellFounded (fun j i : Fin R.n => R.parent i = some j))
    (r : Sig R.n) (s : Fin R.n → Sig R.n) (hM : 0 < MixN R W Y (Fin.last R.n) r)
    (hw : 0 < weight R.parent (TT R W Y) r s) :
    (Astar R s).card = r.1.2.val := by
  have hT : ∀ ξ, 0 < TT R W Y ξ (nodeF R.n s r (parentNode R ξ)) (s ξ) := by
    intro ξ
    have := factor_pos _ (fun ξ => TT_nonneg h ξ _ _) hw ξ
    rwa [pv_nodeF] at this
  have hKQ : ∀ ξ, 0 < K R Y (parentNode R ξ) (nodeF R.n s r (parentNode R ξ)).1 ξ
      ((nodeF R.n s r (parentNode R ξ)).2 ξ.castSucc)
      ((nodeF R.n s r (parentNode R ξ)).2 ξ.succ) (s ξ).1 ∧
      0 < Q R W Y ξ.castSucc (s ξ).1 (s ξ).2 := by
    intro ξ
    exact pos_both (K_nonneg h _ _ _ _ _ _) (Q_nonneg h _ _ _) (hT ξ)
  have helper : ∀ ξ, (0 < W (parentNode R ξ) 0 (nodeF R.n s r (parentNode R ξ)).1 0 ∧
      0 < Q R W Y (parentNode R ξ) (nodeF R.n s r (parentNode R ξ)).1
        (nodeF R.n s r (parentNode R ξ)).2) →
      ((nodeF R.n s r (parentNode R ξ)).2 ξ.succ).val =
        ((nodeF R.n s r (parentNode R ξ)).2 ξ.castSucc).val + beta R ξ (s ξ).1 ∧
      0 < W ξ.castSucc 0 (s ξ).1 0 := by
    intro ξ hg
    obtain ⟨-, -, -, hD⟩ := chain_supp h _ _ _ hg.1 hg.2
    have hD' := hD ξ rfl
    have hK := (hKQ ξ).1
    unfold K at hK
    rw [if_pos hD'] at hK
    have hnum := (div_pos_iff_of_pos_right hD').mp hK
    split_ifs at hnum with heq
    · refine ⟨heq.symm, ?_⟩
      rw [cf_law h ξ (s ξ).1]
      refine lt_of_lt_of_le hnum ?_
      calc _ ≤ ∑ c, Y (parentNode R ξ) ξ (nodeF R.n s r (parentNode R ξ)).1 c (s ξ).1 :=
            Finset.single_le_sum (f := fun c => Y (parentNode R ξ) ξ
              (nodeF R.n s r (parentNode R ξ)).1 c (s ξ).1)
              (fun c _ => cf_Y h _ _ _ _ _) (Finset.mem_univ _)
        _ ≤ _ := Finset.single_le_sum (f := fun a => ∑ c, Y (parentNode R ξ) ξ a c (s ξ).1)
              (fun a _ => Finset.sum_nonneg (fun c _ => cf_Y h _ _ _ _ _)) (Finset.mem_univ _)
    · exact absurd hnum (lt_irrefl _)
  have hroot : 0 < W (Fin.last R.n) 0 r.1 0 ∧ 0 < Q R W Y (Fin.last R.n) r.1 r.2 :=
    pos_both (cf_W h _ _ _ _) (Q_nonneg h _ _ _) hM
  have hrecv : ∀ ξ, 0 < W ξ.castSucc 0 (s ξ).1 0 := by
    intro ξ
    induction ξ using hwf.induction with
    | _ ξ ih =>
    apply (helper ξ _).2
    cases hp : R.parent ξ with
    | none => rw [parentNode_none hp, nodeF_last]; exact hroot
    | some p => rw [parentNode_some hp, nodeF_cs]; exact ⟨ih p hp, (hKQ p).2⟩
  have hgood : ∀ j, 0 < W j 0 (nodeF R.n s r j).1 0 ∧
      0 < Q R W Y j (nodeF R.n s r j).1 (nodeF R.n s r j).2 := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [nodeF_last]; exact hroot
    | cast ξ => rw [nodeF_cs]; exact ⟨hrecv ξ, (hKQ ξ).2⟩
  have hk : ∀ j : Fin (R.n + 1), ((nodeF R.n s r j).1.2).val =
      ∑ ξ, (if parentNode R ξ = j then beta R ξ (s ξ).1 else 0) := by
    intro j
    obtain ⟨hc0, hcl, hskip, -⟩ := chain_supp h j _ _ (hgood j).1 (hgood j).2
    have ht := telescope (fun k => ((nodeF R.n s r j).2 k).val)
      (fun ξ => if parentNode R ξ = j then beta R ξ (s ξ).1 else 0) (by
        intro ξ
        by_cases hp : parentNode R ξ = j
        · rw [if_pos hp]
          have := (helper ξ (by rw [hp]; exact hgood j)).1
          rw [hp] at this
          exact this
        · rw [if_neg hp, hskip ξ hp, add_zero])
    rw [hcl, hc0] at ht
    simpa using ht
  have h1 : ∑ j : Fin (R.n + 1), ((nodeF R.n s r j).1.2).val = ∑ ξ : Fin R.n, beta R ξ (s ξ).1 := by
    rw [Finset.sum_congr rfl (fun j _ => hk j), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [Finset.sum_ite_eq]
    simp
  rw [Fin.sum_univ_castSucc] at h1
  simp only [nodeF_cs, nodeF_last] at h1
  have h2 : ∑ ξ : Fin R.n, beta R ξ (s ξ).1 =
      ∑ ξ : Fin R.n, ((s ξ).1.2).val + (Astar R s).card := by
    unfold beta Astar
    rw [Finset.sum_add_distrib, Finset.card_filter]
  omega

end FPCS

open Classical
open scoped NNReal ENNReal
open ForestPersuasion.Symmetric ForestPersuasion.Compact

namespace FPCS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable def fN (I : Instance) (k : ℕ) : ℝ :=
  if hk : k < I.val.n + 1 then ((I.val.senderUtility ⟨k, hk⟩ : ℚ) : ℝ) else 0

theorem fN_nonneg (I : Instance) (k : ℕ) : 0 ≤ fN I k := by
  unfold fN
  split_ifs
  · exact_mod_cast I.property.2.1 _
  · exact le_refl _

theorem util_eq (I : Instance) (S : Finset (Fin I.val.n)) :
    ((I.utility S : ℝ≥0) : ℝ) = fN I S.card := by
  have hk : S.card < I.val.n + 1 := by
    have := Finset.card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  unfold fN
  rw [dif_pos hk]
  rfl

theorem fN_fin (I : Instance) (k : Fin (I.val.n + 1)) :
    fN I k.val = ((I.val.senderUtility k : ℚ) : ℝ) := by
  unfold fN
  rw [dif_pos k.isLt]

theorem main (I : Instance) (val : ℝ) (W : Wt I.val) (Y : Yt I.val) (h : CFeas I.val val W Y) :
    ∃ (M : Type) (σ : Scheme I.val.n M), value I.val.model I.utility σ = val := by
  have hv := I.property
  have hp0 : 0 < (I.val.prior : ℝ) := hv.1.2.1
  have hp1 : (I.val.prior : ℝ) < 1 := hv.1.2.2.1
  have hwf : WellFounded (fun j i : Fin I.val.n => I.val.parent i = some j) := hv.1.1
  have hs : ∀ w, ∑ s, ENNReal.ofReal (wt I.val W Y w s) = 1 := by
    intro w
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => wt_nonneg h hp0 hp1 w s),
      wt_sum h hwf hp0 hp1 w, ENNReal.ofReal_one]
  refine ⟨Sig I.val.n, sch I.val W Y hs, ?_⟩
  have hSV : ∀ w, stateValue I.val.model I.utility (sch I.val W Y hs) w =
      ∑ s, wt I.val W Y w s * fN I (Astar I.val s).card := by
    intro w
    unfold stateValue
    rw [tsum_fintype]
    have e : ∀ s, (sch I.val W Y hs) w s *
        ((I.utility (adopters I.val.model (sch I.val W Y hs) s) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (wt I.val W Y w s * fN I (Astar I.val s).card) := by
      intro s
      simp only [sch, PMF.ofFintype_apply]
      rw [ENNReal.ofReal_mul (wt_nonneg h hp0 hp1 w s)]
      by_cases hw0 : wt I.val W Y w s = 0
      · rw [hw0, ENNReal.ofReal_zero, zero_mul, zero_mul]
      · have hpos : 0 < wt I.val W Y w s :=
          lt_of_le_of_ne (wt_nonneg h hp0 hp1 w s) (Ne.symm hw0)
        have hadopt : adopters I.val.model (sch I.val W Y hs) s = Astar I.val s := by
          unfold adopters Astar
          apply Finset.filter_congr
          intro i _
          rw [posterior_supp h hwf hp0 hp1 hs w s hpos i, adopts_iff hv.1]
        congr 1
        rw [hadopt, ← ENNReal.ofReal_coe_nnreal, util_eq]
    rw [Finset.sum_congr rfl (fun s _ => e s), ← ENNReal.ofReal_sum_of_nonneg,
      ENNReal.toReal_ofReal]
    · exact Finset.sum_nonneg (fun s _ => mul_nonneg (wt_nonneg h hp0 hp1 w s) (fN_nonneg I _))
    · intro s _; exact mul_nonneg (wt_nonneg h hp0 hp1 w s) (fN_nonneg I _)
  have hwmix : ∀ s, (I.val.prior : ℝ) * wt I.val W Y true s +
      (1 - (I.val.prior : ℝ)) * wt I.val W Y false s =
      ∑ r, MixN I.val W Y (Fin.last I.val.n) r * weight I.val.parent (TT I.val W Y) r s := by
    intro s
    unfold wt
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← rho_mix h hp0 hp1 r]
    simp only [muW, if_true, Bool.false_eq_true, if_false]
    ring
  unfold value
  rw [hSV true, hSV false]
  have hpr : I.val.model.prior = (I.val.prior : ℝ) := rfl
  rw [hpr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun s _ => show (I.val.prior : ℝ) * (wt I.val W Y true s *
      fN I (Astar I.val s).card) + (1 - (I.val.prior : ℝ)) * (wt I.val W Y false s *
      fN I (Astar I.val s).card) = (∑ r, MixN I.val W Y (Fin.last I.val.n) r *
        weight I.val.parent (TT I.val W Y) r s) * fN I (Astar I.val s).card by
      rw [← hwmix s]; ring)]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e3 : ∀ r s, MixN I.val W Y (Fin.last I.val.n) r * weight I.val.parent (TT I.val W Y) r s *
      fN I (Astar I.val s).card = MixN I.val W Y (Fin.last I.val.n) r *
        weight I.val.parent (TT I.val W Y) r s * fN I r.1.2.val := by
    intro r s
    by_cases hz : MixN I.val W Y (Fin.last I.val.n) r * weight I.val.parent (TT I.val W Y) r s = 0
    · rw [hz, zero_mul, zero_mul]
    · obtain ⟨hM, hw⟩ := pos_both (MixN_nonneg h _ _) (weight_nonneg h r s)
        (lt_of_le_of_ne (mul_nonneg (MixN_nonneg h _ _) (weight_nonneg h r s)) (Ne.symm hz))
      rw [count_supp h hwf r s hM hw]
  rw [Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => e3 r s))]
  have e4 : ∀ r : Sig I.val.n, ∑ s, MixN I.val W Y (Fin.last I.val.n) r *
      weight I.val.parent (TT I.val W Y) r s * fN I r.1.2.val =
      MixN I.val W Y (Fin.last I.val.n) r * fN I r.1.2.val := by
    intro r
    have : ∀ s, MixN I.val W Y (Fin.last I.val.n) r * weight I.val.parent (TT I.val W Y) r s *
        fN I r.1.2.val = (MixN I.val W Y (Fin.last I.val.n) r * fN I r.1.2.val) *
          weight I.val.parent (TT I.val W Y) r s := fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => this s), ← Finset.mul_sum,
      weight_sum I.val.parent hwf _ (TT_sum h) r, mul_one]
  rw [Finset.sum_congr rfl (fun r _ => e4 r), cf_obj h, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  unfold MixN
  dsimp only
  have : ∀ c, W (Fin.last I.val.n) 0 a 0 * Q I.val W Y (Fin.last I.val.n) a c * fN I a.2.val =
      (W (Fin.last I.val.n) 0 a 0 * fN I a.2.val) * Q I.val W Y (Fin.last I.val.n) a c :=
    fun c => by ring
  rw [Finset.sum_congr rfl (fun c _ => this c), ← Finset.mul_sum, Q_sum h, mul_one, fN_fin]
  ring

end FPCS

open ForestPersuasion.Symmetric ForestPersuasion.Compact in
theorem solution (I : Instance) (val : ℝ)
    (W : Fin (I.val.n + 1) → Fin (I.val.n + 1) → St I.val.n → Fin (I.val.n + 1) → ℝ)
    (Y : Fin (I.val.n + 1) → Fin I.val.n → St I.val.n → Fin (I.val.n + 1) → St I.val.n → ℝ)
    (h : CFeas I.val val W Y) :
    ∃ (M : Type) (σ : Scheme I.val.n M), value I.val.model I.utility σ = val :=
  FPCS.main I val W Y h
