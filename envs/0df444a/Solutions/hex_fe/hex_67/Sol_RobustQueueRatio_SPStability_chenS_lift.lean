-- Prove2me | solution 1 for RobustQueueRatio.SPStability.chenS_lift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:51.672795+00:00
-- url     : https://prove2.me/submissions/0417a667-b0af-4440-bf44-b46dab890723

import Mathlib
import Definitions.hex_ea.hex_61.Def_RobustQueueRatio_SPStability_ChenS
import Definitions.hex_e1.hex_9a.Def_RobustQueueRatio_SPStability_WorkloadChenCert

open Matrix RobustQueueRatio.SPStability

namespace CSSeg

set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `A` is an S-matrix on the principal block `c`, witnessed by a vector supported on `c`. -/
def SOn (A : Matrix ι ι ℝ) (c : Finset ι) : Prop :=
  ∃ u : ι → ℝ, (∀ i ∈ c, 0 < u i) ∧ (∀ i ∉ c, u i = 0) ∧ ∀ i ∈ c, 0 < (A *ᵥ u) i

noncomputable def supp (v : ι → ℝ) : Finset ι := Finset.univ.filter (fun i => v i ≠ 0)

lemma mem_supp {v : ι → ℝ} {i : ι} : i ∈ supp v ↔ v i ≠ 0 := by simp [supp]

lemma ssm_aux (A : Matrix ι ι ℝ) : ∀ (n : ℕ) (v : ι → ℝ), (supp v).card ≤ n → (∀ i, 0 ≤ v i) →
    v ≠ 0 → (∀ c, c ⊆ supp v → c.Nonempty → SOn A c) → ∃ i, 0 < v i ∧ 0 < (A *ᵥ v) i := by
  intro n
  induction n with
  | zero =>
    intro v hcard _ hv0 _
    exfalso; apply hv0
    have : supp v = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    funext i
    by_contra h
    have : i ∈ supp v := mem_supp.mpr h
    simp_all
  | succ n ih =>
    intro v hcard hv hv0 hS
    by_contra hcon
    push Not at hcon
    have hDne : (supp v).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hv0; funext i; by_contra h
      have : i ∈ supp v := mem_supp.mpr h
      simp_all
    obtain ⟨u, hupos, huzero, hAu⟩ := hS (supp v) (Finset.Subset.refl _) hDne
    set s := (supp v).inf' hDne (fun i => v i / u i) with hs
    obtain ⟨i₀, hi₀D, hi₀⟩ := Finset.exists_mem_eq_inf' hDne (fun i => v i / u i)
    have hvpos : ∀ i ∈ supp v, 0 < v i := fun i hi =>
      lt_of_le_of_ne (hv i) (Ne.symm (mem_supp.mp hi))
    have hspos : 0 < s := by
      rw [hs, Finset.lt_inf'_iff]
      intro i hi; exact div_pos (hvpos i hi) (hupos i hi)
    set v' : ι → ℝ := v - s • u with hv'
    have hv'nn : ∀ i, 0 ≤ v' i := by
      intro i
      simp only [hv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ supp v
      · have h1 : s ≤ v i / u i := Finset.inf'_le _ hi
        rw [le_div_iff₀ (hupos i hi)] at h1
        linarith
      · rw [huzero i hi]
        have : v i = 0 := by simpa [mem_supp] using hi
        simp [this]
    have hv'i₀ : v' i₀ = 0 := by
      simp only [hv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hs] at hi₀
      rw [hi₀, div_mul_cancel₀ _ (hupos i₀ hi₀D).ne']
      ring
    have hsub : supp v' ⊆ (supp v).erase i₀ := by
      intro i hi
      rw [mem_supp] at hi
      rw [Finset.mem_erase]
      refine ⟨fun h => hi (h ▸ hv'i₀), ?_⟩
      rw [mem_supp]
      intro hvi
      apply hi
      have : i ∉ supp v := by simp [mem_supp, hvi]
      simp [hv', hvi, huzero i this]
    have hAv' : ∀ i, (A *ᵥ v') i = (A *ᵥ v) i - s * (A *ᵥ u) i := by
      intro i
      simp [hv', Matrix.mulVec_sub, Matrix.mulVec_smul]
    by_cases hv'0 : v' = 0
    · have hi := hcon i₀ (hvpos i₀ hi₀D)
      have := congrFun hv'0 i₀
      have h2 := hAv' i₀
      rw [hv'0] at h2
      simp only [Matrix.mulVec_zero, Pi.zero_apply] at h2
      have := hAu i₀ hi₀D
      nlinarith
    · have hcard' : (supp v').card ≤ n := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hi₀D] at this
        omega
      obtain ⟨i, hi1, hi2⟩ := ih v' hcard' hv'nn hv'0
        (fun c hc hcne => hS c (hc.trans (hsub.trans (Finset.erase_subset _ _))) hcne)
      have hiD : i ∈ supp v := by
        have : i ∈ supp v' := mem_supp.mpr hi1.ne'
        exact Finset.mem_of_mem_erase (hsub this)
      have h3 := hcon i (hvpos i hiD)
      have h4 := hAu i hiD
      rw [hAv'] at hi2
      nlinarith

/-- Strict semimonotonicity from S-ness of all principal blocks inside the support. -/
lemma ssm (A : Matrix ι ι ℝ) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0)
    (hS : ∀ c, c ⊆ supp v → c.Nonempty → SOn A c) : ∃ i, 0 < v i ∧ 0 < (A *ᵥ v) i :=
  ssm_aux A _ v le_rfl hv hv0 hS

end CSSeg



namespace CSSeg
set_option linter.unusedSectionVars false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
lemma sum_subtype_of_zero (b : Finset ι) (f : ι → ℝ) (hf : ∀ j, j ∉ b → f j = 0) :
    ∑ j : b, f j.val = ∑ j, f j := by
  rw [Finset.sum_coe_sort b f]
  exact Finset.sum_subset (Finset.subset_univ b) (fun j _ hj => hf j hj)

lemma S_sub_iff (M : Matrix ι ι ℝ) (b : Finset ι) :
    IsSMatrix (M.submatrix (Subtype.val : b → ι) Subtype.val) ↔ SOn M b := by
  constructor
  · rintro ⟨u', hu', hMu'⟩
    set u : ι → ℝ := fun i => if h : i ∈ b then u' ⟨i, h⟩ else 0 with hu
    have hsum : ∀ i, (M *ᵥ u) i = ∑ j : b, M i j.val * u' j := by
      intro i
      simp only [mulVec, dotProduct]
      rw [← sum_subtype_of_zero b (fun j => M i j * u j) (fun j hj => by simp [hu, hj])]
      apply Finset.sum_congr rfl; intro j _; simp [hu, j.2]
    refine ⟨u, fun i hi => by simp [hu, hi, hu'], fun i hi => by simp [hu, hi], fun i hi => ?_⟩
    rw [hsum]
    have := hMu' ⟨i, hi⟩
    simpa [mulVec, dotProduct] using this
  · rintro ⟨u, hupos, huzero, hMu⟩
    refine ⟨fun j => u j.val, fun j => hupos j.val j.2, fun i => ?_⟩
    have := hMu i.val i.2
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [sum_subtype_of_zero b (fun j => M i.val j * u j) (fun j hj => by simp [huzero j hj])]
    simpa [mulVec, dotProduct] using this
end CSSeg

namespace ChenLift

variable {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J) (p : Fin J → ℝ)

def dk : Fin J → ℝ := fun i => B₁ i k - B₂ i k

lemma Bt_mulVec (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (t : ℝ) (v : Fin J → ℝ) :
    (t • B₁ + (1 - t) • B₂) *ᵥ v = B₂ *ᵥ v + (t * v k) • dk B₁ B₂ k := by
  funext i
  simp only [mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply, dk]
  have h1 : ∑ j, (t * B₁ i j + (1 - t) * B₂ i j) * v j
      = ∑ j, B₂ i j * v j + t * ∑ j, (B₁ i j - B₂ i j) * v j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; ring
  have h2 : ∑ j, (B₁ i j - B₂ i j) * v j = (B₁ i k - B₂ i k) * v k := by
    apply Finset.sum_eq_single k
    · intro j _ hj; rw [hcol i j hj]; ring
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [h1, h2]; ring

lemma B1_mulVec (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (v : Fin J → ℝ) :
    B₁ *ᵥ v = B₂ *ᵥ v + (v k) • dk B₁ B₂ k := by
  have := Bt_mulVec B₁ B₂ k hcol 1 v
  simpa using this

lemma sum_update (h y : Fin J → ℝ) (c₁ c₂ : ℝ) :
    ∑ i, Function.update h k c₁ i * y i = ∑ i, Function.update h k c₂ i * y i + (c₁ - c₂) * y k := by
  have : ∑ i, (Function.update h k c₁ i - Function.update h k c₂ i) * y i = (c₁ - c₂) * y k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Function.update_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [← this, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

/-- constraint values of a lifted point -/
def Vf (s : ℝ) (y : Fin J → ℝ) (α : ℝ) : Fin J ⊕ Bool → ℝ :=
  Sum.elim (fun i => (B₂ *ᵥ y + α • dk B₁ B₂ k - p) i)
    (fun b => if b then s * α else s * (y k - α))

/-- linear parts of the constraints -/
def Lf (s : ℝ) (y : Fin J → ℝ) (α : ℝ) : Fin J ⊕ Bool → ℝ :=
  Sum.elim (fun i => (B₂ *ᵥ y + α • dk B₁ B₂ k) i)
    (fun b => if b then s * α else s * (y k - α))

lemma Vf_move (s : ℝ) (y ry : Fin J → ℝ) (α rα t : ℝ) (j : Fin J ⊕ Bool) :
    Vf B₁ B₂ k p s (y + t • ry) (α + t * rα) j = Vf B₁ B₂ k p s y α j + t * Lf B₁ B₂ k s ry rα j := by
  cases j with
  | inl i =>
    simp only [Vf, Lf, Sum.elim_inl, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_add, mulVec_smul]
    ring
  | inr b =>
    cases b <;> simp [Vf, Lf] <;> ring

def good (a : Finset (Fin J)) : Fin J ⊕ Bool → Prop
  | .inl i => i ∉ a
  | .inr _ => True

def Lifted (a : Finset (Fin J)) (s : ℝ) (y : Fin J → ℝ) (α : ℝ) : Prop :=
  k ∈ a ∧ (∀ i, i ∉ a → y i = 0) ∧ (∀ i, i ∈ a → Vf B₁ B₂ k p s y α (.inl i) = 0) ∧
    (∀ j, good a j → 0 ≤ Vf B₁ B₂ k p s y α j)

def F (h : Fin J → ℝ) (κ₁ κ₂ : ℝ) (y : Fin J → ℝ) (α : ℝ) : ℝ :=
  ∑ i, Function.update h k κ₂ i * y i + (κ₁ - κ₂) * α

lemma F_move (h : Fin J → ℝ) (κ₁ κ₂ : ℝ) (y ry : Fin J → ℝ) (α rα t : ℝ) :
    F k h κ₁ κ₂ (y + t • ry) (α + t * rα) = F k h κ₁ κ₂ y α + t * F k h κ₁ κ₂ ry rα := by
  simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  have : ∑ i, Function.update h k κ₂ i * (t * ry i) = ∑ i, t * (Function.update h k κ₂ i * ry i) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [this]; ring

lemma F_neg (h : Fin J → ℝ) (κ₁ κ₂ : ℝ) (ry : Fin J → ℝ) (rα : ℝ) :
    F k h κ₁ κ₂ (-ry) (-rα) = - F k h κ₁ κ₂ ry rα := by
  simp only [F, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring

end ChenLift

namespace ChenLift

variable {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J) (p : Fin J → ℝ)

lemma recess (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (a : Finset (Fin J)) (s : ℝ) (hs : s ≠ 0) (ry : Fin J → ℝ) (rα : ℝ)
    (hry : ∀ i, i ∉ a → ry i = 0) (hker : ∀ i, i ∈ a → Lf B₁ B₂ k s ry rα (.inl i) = 0)
    (hnn : ∀ j, good a j → 0 ≤ Lf B₁ B₂ k s ry rα j) : ry = 0 ∧ rα = 0 := by
  have h1 : 0 ≤ s * rα := by simpa [Lf] using hnn (.inr true) trivial
  have h2 : 0 ≤ s * (ry k - rα) := by simpa [Lf] using hnn (.inr false) trivial
  obtain ⟨lb, hlb0, hlb1, hrα⟩ : ∃ lb : ℝ, 0 ≤ lb ∧ lb ≤ 1 ∧ rα = lb * ry k := by
    by_cases hk : ry k = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [hk] at h2
      have : s * rα = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hs
      · simp [h]
    · have hsk : 0 < s * ry k := by
        have : 0 ≤ s * ry k := by nlinarith
        rcases this.lt_or_eq with h | h
        · exact h
        · exact absurd (mul_eq_zero.mp h.symm) (by tauto)
      refine ⟨(s * rα) / (s * ry k), div_nonneg h1 hsk.le, ?_, ?_⟩
      · rw [div_le_one hsk]; nlinarith
      · field_simp
  set Bt := lb • B₁ + (1 - lb) • B₂ with hBt
  obtain ⟨hunit, hcs⟩ := hB lb hlb0 hlb1
  set w := B₂ *ᵥ ry + rα • dk B₁ B₂ k with hw
  have hwB : Bt *ᵥ ry = w := by
    rw [hBt, Bt_mulVec B₁ B₂ k hcol, hw, hrα]
  have hwa : ∀ i, i ∈ a → w i = 0 := fun i hi => by simpa [Lf, hw] using hker i hi
  have hwc : ∀ i, i ∉ a → 0 ≤ w i := fun i hi => by simpa [Lf, hw] using hnn (.inl i) hi
  have hwnn : ∀ i, 0 ≤ w i := by
    intro i; by_cases hi : i ∈ a
    · rw [hwa i hi]
    · exact hwc i hi
  have hry' : ry = Bt⁻¹ *ᵥ w := by
    rw [← hwB, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec]
  have hw0 : w = 0 := by
    by_contra hne
    obtain ⟨i, hi1, hi2⟩ := CSSeg.ssm (Bt⁻¹) w hwnn hne
      (fun c _ hcne => (CSSeg.S_sub_iff _ c).mp (hcs c hcne))
    have hia : i ∉ a := fun hia => by rw [hwa i hia] at hi1; exact lt_irrefl _ hi1
    rw [← hry', hry i hia] at hi2
    exact lt_irrefl _ hi2
  have hry0 : ry = 0 := by rw [hry', hw0, mulVec_zero]
  refine ⟨hry0, ?_⟩
  rw [hrα, hry0]; simp

lemma kernel (a : Finset (Fin J)) :
    ∃ (ry : Fin J → ℝ) (rα : ℝ), (∀ i, i ∉ a → ry i = 0) ∧
      (∀ i, i ∈ a → (B₂ *ᵥ ry + rα • dk B₁ B₂ k) i = 0) ∧ ¬ (ry = 0 ∧ rα = 0) := by
  let M : Matrix a (Option a) ℝ := fun i o => Option.elim o (dk B₁ B₂ k i.val) (fun j => B₂ i.val j.val)
  have hdim : Module.finrank ℝ (a → ℝ) < Module.finrank ℝ (Option a → ℝ) := by
    simp [Module.finrank_fintype_fun_eq_card]
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hdim
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  refine ⟨fun j => if hj : j ∈ a then v (some ⟨j, hj⟩) else 0, v none, ?_, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i hi
    have hMv := congrFun hv ⟨i, hi⟩
    simp only [mulVec, dotProduct, Fintype.sum_option, Pi.zero_apply] at hMv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rw [← CSSeg.sum_subtype_of_zero a (fun j => B₂ i j * (if hj : j ∈ a then v (some ⟨j, hj⟩) else 0))
      (fun j hj => by simp [hj])]
    simp only [M, Option.elim] at hMv
    have : ∑ j : a, B₂ i j.val * (if hj : j.val ∈ a then v (some ⟨j.val, hj⟩) else 0)
        = ∑ j : a, B₂ i j.val * v (some j) := by
      apply Finset.sum_congr rfl; intro j _; simp [j.2]
    rw [this]; linarith
  · rintro ⟨h1, h2⟩
    apply hv0; funext o
    cases o with
    | none => simpa using h2
    | some j =>
      have := congrFun h1 j.val
      simpa [j.2] using this

end ChenLift

namespace ChenLift

variable {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J) (p : Fin J → ℝ)

lemma bdry (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j)
    (h : Fin J → ℝ) (κ₁ κ₂ : ℝ)
    (hc₁ : IsWorkloadChenCert B₁ p (Function.update h k κ₁))
    (hc₂ : IsWorkloadChenCert B₂ p (Function.update h k κ₂))
    (a : Finset (Fin J)) (s : ℝ) (hs : s ≠ 0) (y : Fin J → ℝ) (α : ℝ)
    (hL : Lifted B₁ B₂ k p a s y α)
    (hIH : ∀ i, i ∉ a → ∀ y α, Lifted B₁ B₂ k p (insert i a) s y α → F k h κ₁ κ₂ y α < 0)
    (j : Fin J ⊕ Bool) (hj : good a j) (hj0 : Vf B₁ B₂ k p s y α j = 0) :
    F k h κ₁ κ₂ y α < 0 := by
  obtain ⟨hka, hy0, hya, hyc⟩ := hL
  cases j with
  | inl i =>
    have hi : i ∉ a := hj
    apply hIH i hi y α
    refine ⟨Finset.mem_insert_of_mem hka, fun i' hi' => hy0 i' (fun h => hi' (Finset.mem_insert_of_mem h)),
      fun i' hi' => ?_, fun j' hj' => ?_⟩
    · rcases Finset.mem_insert.mp hi' with rfl | h
      · exact hj0
      · exact hya i' h
    · cases j' with
      | inl i' => exact hyc (.inl i') (fun h => hj' (Finset.mem_insert_of_mem h))
      | inr b => exact hyc (.inr b) trivial
  | inr b =>
    cases b with
    | true =>
      have hα : α = 0 := by
        have : s * α = 0 := by simpa [Vf] using hj0
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hs
        · exact h
      subst hα
      have key := hc₂ a ⟨k, hka⟩ y hy0
        (fun i hi => by have := hya i hi; simp [Vf] at this; linarith)
        (fun i hi => by have := hyc (.inl i) hi; simp [Vf] at this; linarith)
      simp only [F]; linarith
    | false =>
      have hα : α = y k := by
        have : s * (y k - α) = 0 := by simpa [Vf] using hj0
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h hs
        · linarith
      have hB1 := B1_mulVec B₁ B₂ k hcol y
      have key := hc₁ a ⟨k, hka⟩ y hy0
        (fun i hi => by
          have := hya i hi; simp only [Vf, Sum.elim_inl, Pi.sub_apply, Pi.add_apply] at this
          rw [hB1, Pi.add_apply, ← hα]; linarith)
        (fun i hi => by
          have := hyc (.inl i) hi; simp only [Vf, Sum.elim_inl, Pi.sub_apply, Pi.add_apply] at this
          rw [hB1, Pi.add_apply, ← hα]; linarith)
      rw [sum_update k h y κ₁ κ₂] at key
      simp only [F]; rw [hα]; linarith

lemma step (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (h : Fin J → ℝ) (κ₁ κ₂ : ℝ)
    (hc₁ : IsWorkloadChenCert B₁ p (Function.update h k κ₁))
    (hc₂ : IsWorkloadChenCert B₂ p (Function.update h k κ₂))
    (a : Finset (Fin J)) (s : ℝ) (hs : s ≠ 0) (y : Fin J → ℝ) (α : ℝ)
    (hL : Lifted B₁ B₂ k p a s y α)
    (hIH : ∀ i, i ∉ a → ∀ y α, Lifted B₁ B₂ k p (insert i a) s y α → F k h κ₁ κ₂ y α < 0) :
    F k h κ₁ κ₂ y α < 0 := by
  classical
  by_cases hb : ∃ j, good a j ∧ Vf B₁ B₂ k p s y α j = 0
  · obtain ⟨j, hj, hj0⟩ := hb
    exact bdry B₁ B₂ k p hcol h κ₁ κ₂ hc₁ hc₂ a s hs y α hL hIH j hj hj0
  push Not at hb
  obtain ⟨hka, hy0, hya, hyc⟩ := hL
  have hpos : ∀ j, good a j → 0 < Vf B₁ B₂ k p s y α j :=
    fun j hj => lt_of_le_of_ne (hyc j hj) (Ne.symm (hb j hj))
  obtain ⟨ry0, rα0, hry0, hker0, hne0⟩ := kernel B₁ B₂ k a
  -- choose the direction along which F does not decrease
  obtain ⟨ry, rα, hry, hker, hne, hF⟩ : ∃ (ry : Fin J → ℝ) (rα : ℝ), (∀ i, i ∉ a → ry i = 0) ∧
      (∀ i, i ∈ a → (B₂ *ᵥ ry + rα • dk B₁ B₂ k) i = 0) ∧ ¬ (ry = 0 ∧ rα = 0) ∧
      0 ≤ F k h κ₁ κ₂ ry rα := by
    by_cases hF0 : 0 ≤ F k h κ₁ κ₂ ry0 rα0
    · exact ⟨ry0, rα0, hry0, hker0, hne0, hF0⟩
    · refine ⟨-ry0, -rα0, fun i hi => by simp [hry0 i hi], fun i hi => ?_, ?_, ?_⟩
      · have := hker0 i hi
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_neg, Pi.neg_apply] at this ⊢
        linarith
      · rintro ⟨h1, h2⟩; apply hne0; exact ⟨neg_eq_zero.mp h1, neg_eq_zero.mp h2⟩
      · rw [F_neg]; linarith
  have hker' : ∀ i, i ∈ a → Lf B₁ B₂ k s ry rα (.inl i) = 0 := fun i hi => by
    simpa [Lf] using hker i hi
  have hneg : ∃ j, good a j ∧ Lf B₁ B₂ k s ry rα j < 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (recess B₁ B₂ k hcol hB a s hs ry rα hry hker' hcon)
  set S := Finset.univ.filter (fun j => good a j ∧ Lf B₁ B₂ k s ry rα j < 0) with hS
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hneg; exact ⟨j, by simp [hS, hj]⟩
  set t := S.inf' hSne (fun j => Vf B₁ B₂ k p s y α j / (- Lf B₁ B₂ k s ry rα j)) with ht
  obtain ⟨j₀, hj₀S, hj₀⟩ := Finset.exists_mem_eq_inf' hSne
    (fun j => Vf B₁ B₂ k p s y α j / (- Lf B₁ B₂ k s ry rα j))
  have hmemS : ∀ j, j ∈ S ↔ good a j ∧ Lf B₁ B₂ k s ry rα j < 0 := by
    intro j; simp [hS]
  have htpos : 0 < t := by
    rw [ht, Finset.lt_inf'_iff]
    intro j hj
    obtain ⟨hg, hl⟩ := (hmemS j).mp hj
    exact div_pos (hpos j hg) (by linarith)
  have hcons : ∀ j, good a j → 0 ≤ Vf B₁ B₂ k p s y α j + t * Lf B₁ B₂ k s ry rα j := by
    intro j hj
    by_cases hl : Lf B₁ B₂ k s ry rα j < 0
    · have hle : t ≤ Vf B₁ B₂ k p s y α j / (- Lf B₁ B₂ k s ry rα j) :=
        Finset.inf'_le _ ((hmemS j).mpr ⟨hj, hl⟩)
      rw [le_div_iff₀ (by linarith)] at hle
      linarith
    · push Not at hl
      have := hpos j hj
      nlinarith
  obtain ⟨hj₀g, hj₀l⟩ := (hmemS j₀).mp hj₀S
  have hzero : Vf B₁ B₂ k p s y α j₀ + t * Lf B₁ B₂ k s ry rα j₀ = 0 := by
    rw [← ht] at hj₀
    rw [hj₀]
    have hne' : Lf B₁ B₂ k s ry rα j₀ ≠ 0 := by linarith
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hne']
    ring
  have hL' : Lifted B₁ B₂ k p a s (y + t • ry) (α + t * rα) := by
    refine ⟨hka, fun i hi => by simp [hy0 i hi, hry i hi], fun i hi => ?_, fun j hj => ?_⟩
    · rw [Vf_move, hya i hi, hker' i hi]; ring
    · rw [Vf_move]; exact hcons j hj
  have hb' := bdry B₁ B₂ k p hcol h κ₁ κ₂ hc₁ hc₂ a s hs (y + t • ry) (α + t * rα) hL' hIH j₀ hj₀g
    (by rw [Vf_move]; exact hzero)
  rw [F_move] at hb'
  nlinarith

lemma claim (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (h : Fin J → ℝ) (κ₁ κ₂ : ℝ)
    (hc₁ : IsWorkloadChenCert B₁ p (Function.update h k κ₁))
    (hc₂ : IsWorkloadChenCert B₂ p (Function.update h k κ₂))
    (s : ℝ) (hs : s ≠ 0) :
    ∀ n : ℕ, ∀ a : Finset (Fin J), (Finset.univ \ a).card ≤ n → ∀ y α,
      Lifted B₁ B₂ k p a s y α → F k h κ₁ κ₂ y α < 0 := by
  intro n
  induction n with
  | zero =>
    intro a ha y α hL
    apply step B₁ B₂ k p hcol hB h κ₁ κ₂ hc₁ hc₂ a s hs y α hL
    intro i hi
    exfalso
    have : (Finset.univ \ a) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp ha)
    have hmem : i ∈ Finset.univ \ a := by simp [hi]
    rw [this] at hmem; exact absurd hmem (Finset.notMem_empty i)
  | succ n ih =>
    intro a ha y α hL
    apply step B₁ B₂ k p hcol hB h κ₁ κ₂ hc₁ hc₂ a s hs y α hL
    intro i hi y' α' hL'
    apply ih (insert i a) _ y' α' hL'
    have hsub : Finset.univ \ insert i a = (Finset.univ \ a).erase i := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    rw [hsub, Finset.card_erase_of_mem (by simp [hi])]
    omega

end ChenLift

open ChenLift in
theorem solution {J : ℕ} (B₁ B₂ : Matrix (Fin J) (Fin J) ℝ) (k : Fin J)
    (hcol : ∀ i j, j ≠ k → B₁ i j = B₂ i j) (p : Fin J → ℝ)
    (hB : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (t • B₁ + (1 - t) • B₂).det ∧ IsCompletelyS (t • B₁ + (1 - t) • B₂)⁻¹)
    (h : Fin J → ℝ) (κ₁ κ₂ : ℝ)
    (hc₁ : IsWorkloadChenCert B₁ p (Function.update h k κ₁))
    (hc₂ : IsWorkloadChenCert B₂ p (Function.update h k κ₂))
    (lam : ℝ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) :
    IsWorkloadChenCert (lam • B₁ + (1 - lam) • B₂) p
      (Function.update h k (lam * κ₁ + (1 - lam) * κ₂)) := by
  intro a ha y hy0 hya hyc
  have hBl := Bt_mulVec B₁ B₂ k hcol lam y
  by_cases hka : k ∈ a
  · set s : ℝ := if 0 ≤ y k then 1 else -1 with hs
    have hs0 : s ≠ 0 := by rw [hs]; split_ifs <;> norm_num
    have hL : Lifted B₁ B₂ k p a s y (lam * y k) := by
      refine ⟨hka, hy0, fun i hi => ?_, fun j hj => ?_⟩
      · have := hya i hi
        simp only [Vf, Sum.elim_inl, Pi.sub_apply]
        rw [← hBl, this]; ring
      · cases j with
        | inl i =>
          have := hyc i hj
          simp only [Vf, Sum.elim_inl, Pi.sub_apply]
          rw [← hBl]; linarith
        | inr b =>
          cases b <;> simp only [Vf, Sum.elim_inr, if_true, Bool.false_eq_true, if_false] <;>
            rw [hs] <;> split_ifs with hk <;> nlinarith
    have key := claim B₁ B₂ k p hcol hB h κ₁ κ₂ hc₁ hc₂ s hs0 _ a le_rfl y (lam * y k) hL
    simp only [F] at key
    rw [sum_update k h y (lam * κ₁ + (1 - lam) * κ₂) κ₂]
    nlinarith
  · have hyk : y k = 0 := hy0 k hka
    rw [hyk, mul_zero, zero_smul, add_zero] at hBl
    have key := hc₂ a ha y hy0 (fun i hi => by rw [← hBl]; exact hya i hi)
      (fun i hi => by rw [← hBl]; exact hyc i hi)
    rw [sum_update k h y (lam * κ₁ + (1 - lam) * κ₂) κ₂, hyk]
    linarith
