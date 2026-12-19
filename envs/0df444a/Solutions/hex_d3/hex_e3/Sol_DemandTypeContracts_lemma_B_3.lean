-- Prove2me | solution 1 for DemandTypeContracts.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:52:03.351106+00:00
-- url     : https://prove2.me/submissions/d86b3dbb-a630-49cb-a05f-410fa19f4c7d

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open DemandTypeContracts Finset

namespace P2DTC

def DemN (g : Finset (Fin 3) → ℕ) (c : Fin 3 → ℕ) (S : Finset (Fin 3)) : Prop :=
  ∀ T : Finset (Fin 3), g T + ∑ i ∈ S, c i ≤ g S + ∑ i ∈ T, c i

instance (g : Finset (Fin 3) → ℕ) (c : Fin 3 → ℕ) (S : Finset (Fin 3)) : Decidable (DemN g c S) :=
  inferInstanceAs (Decidable (∀ T : Finset (Fin 3), _))

lemma dem_iff (g : Finset (Fin 3) → ℕ) (c : Fin 3 → ℕ) (S : Finset (Fin 3)) :
    IsDemanded (fun S => (g S : ℝ)) (fun j => (c j : ℝ)) S ↔ DemN g c S := by
  unfold IsDemanded DemN buyerUtility bundleCost
  refine forall_congr' fun T => ?_
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  constructor <;> intro h <;> linarith

def inc (c : Fin 3 → ℕ) (a : Fin 3) (d : ℕ) : Fin 3 → ℕ := fun j => c j + if j = a then d else 0

lemma opi (c : Fin 3 → ℕ) (a : Fin 3) (d : ℕ) :
    onePriceIncrease (fun j => (c j : ℝ)) a (d : ℝ) = fun j => ((inc c a d j : ℕ) : ℝ) := by
  funext j; simp only [onePriceIncrease, inc]; split_ifs <;> simp

def condG (A : Finset (Fin 3)) (a : Fin 3) (S T : Finset (Fin 3)) : Prop :=
  if a ∈ A then S ∩ (A \ {a}) ⊆ T ∧ T \ A ⊆ S else S \ (A ∪ {a}) ⊆ T ∧ T ∩ A ⊆ S

instance (A : Finset (Fin 3)) (a : Fin 3) (S T : Finset (Fin 3)) : Decidable (condG A a S T) := by
  unfold condG; infer_instance

def Wit (g : Finset (Fin 3) → ℕ) (A : Finset (Fin 3))
    (w : (Fin 3 → ℕ) × Fin 3 × ℕ × Finset (Fin 3)) : Prop :=
  DemN g w.1 w.2.2.2 ∧ ∀ T, DemN g (inc w.1 w.2.1 w.2.2.1) T → ¬ condG A w.2.1 w.2.2.2 T

instance (g : Finset (Fin 3) → ℕ) (A : Finset (Fin 3))
    (w : (Fin 3 → ℕ) × Fin 3 × ℕ × Finset (Fin 3)) : Decidable (Wit g A w) := by
  unfold Wit; infer_instance

lemma notGSC (g : Finset (Fin 3) → ℕ) (W : List ((Fin 3 → ℕ) × Fin 3 × ℕ × Finset (Fin 3)))
    (h : ∀ A : Finset (Fin 3), ∃ w ∈ W, Wit g A w) : ¬ IsGSC (fun S => (g S : ℝ)) := by
  rintro ⟨_, A, hA⟩
  obtain ⟨⟨c, a, d, S⟩, -, hS, hT⟩ := h A
  obtain ⟨T, hTd, hc⟩ := hA (fun j => (c j : ℝ)) a d S (fun i => by positivity) (by positivity)
    ((dem_iff g c S).2 hS)
  rw [opi, dem_iff] at hTd
  exact hT T hTd (by simpa [condG] using hc)

def UltraN (g : Finset (Fin 3) → ℕ) : Prop :=
  ∀ S T : Finset (Fin 3), S.card ≤ T.card → ∀ x ∈ S \ T, ∃ y ∈ T \ S,
    g S + g T ≤ g (insert y (S \ {x})) + g (insert x (T \ {y}))

instance (g : Finset (Fin 3) → ℕ) : Decidable (UltraN g) := by unfold UltraN; infer_instance

lemma ultra_iff (g : Finset (Fin 3) → ℕ) : IsUltra (fun S => (g S : ℝ)) ↔ UltraN g := by
  unfold IsUltra UltraN
  constructor
  · rintro ⟨-, h⟩ S T hc x hx
    obtain ⟨y, hy, h2⟩ := h S T hc x hx
    exact ⟨y, hy, by beta_reduce at h2; exact_mod_cast h2⟩
  · intro h
    refine ⟨fun S => by positivity, fun S T hc x hx => ?_⟩
    obtain ⟨y, hy, h2⟩ := h S T hc x hx
    exact ⟨y, hy, by beta_reduce; exact_mod_cast h2⟩

def SupN (g : Finset (Fin 3) → ℕ) : Prop :=
  ∀ (S T : Finset (Fin 3)) (j : Fin 3), S ⊆ T → j ∉ T →
    g (insert j S) + g T ≤ g (insert j T) + g S

instance (g : Finset (Fin 3) → ℕ) : Decidable (SupN g) := by unfold SupN; infer_instance

lemma sup_iff (g : Finset (Fin 3) → ℕ) : IsSupermodular (fun S => (g S : ℝ)) ↔ SupN g := by
  unfold IsSupermodular SupN
  constructor
  · rintro ⟨-, h⟩ S T j h1 h2
    have := h S T j h1 h2
    have : ((g (insert j S) + g T : ℕ) : ℝ) ≤ ((g (insert j T) + g S : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    refine ⟨fun S => by positivity, fun S T j h1 h2 => ?_⟩
    have : ((g (insert j S) + g T : ℕ) : ℝ) ≤ ((g (insert j T) + g S : ℕ) : ℝ) := by
      exact_mod_cast h S T j h1 h2
    push_cast at this; linarith

def MonoN (g : Finset (Fin 3) → ℕ) : Prop := ∀ S T : Finset (Fin 3), S ⊆ T → g S ≤ g T

instance (g : Finset (Fin 3) → ℕ) : Decidable (MonoN g) := by unfold MonoN; infer_instance

lemma mono_iff (g : Finset (Fin 3) → ℕ) : MonotoneValuation (fun S => (g S : ℝ)) ↔ MonoN g := by
  unfold MonotoneValuation MonoN
  exact forall_congr' fun S => forall_congr' fun T => forall_congr' fun _ => Nat.cast_le

end P2DTC

namespace P2DTC

lemma cost_inc {n : ℕ} (p : Price n) (a : Fin n) (δ : ℝ) (R : Bundle n) :
    bundleCost (onePriceIncrease p a δ) R = bundleCost p R + if a ∈ R then δ else 0 := by
  unfold bundleCost onePriceIncrease
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']

lemma condG_self (A : Finset (Fin 3)) (a : Fin 3) (S : Finset (Fin 3)) : condG A a S S := by
  unfold condG
  split_ifs
  · exact ⟨Finset.inter_subset_left, Finset.sdiff_subset⟩
  · exact ⟨Finset.sdiff_subset, Finset.inter_subset_left⟩

lemma gsc_of (f : Valuation 3) (hf : NonnegativeValuation f) (A : Finset (Fin 3))
    (h : ∀ p : Price 3, priceNonnegative p → ∀ a S, a ∈ S → IsDemanded f p S →
      ∃ T, a ∉ T ∧ (∀ R, a ∉ R → buyerUtility f p R ≤ buyerUtility f p T) ∧ condG A a S T) :
    IsGSC f := by
  refine ⟨hf, A, fun p a δ S hp hδ hS => ?_⟩
  have hu : ∀ R, buyerUtility f (onePriceIncrease p a δ) R =
      buyerUtility f p R - if a ∈ R then δ else 0 := by
    intro R; unfold buyerUtility; rw [cost_inc]; ring
  by_cases haS : a ∈ S
  · by_cases hc : ∀ R, a ∉ R → buyerUtility f p R ≤ buyerUtility f p S - δ
    · refine ⟨S, fun R => ?_, by simpa [condG] using condG_self A a S⟩
      rw [hu, hu, if_pos haS]
      by_cases haR : a ∈ R
      · rw [if_pos haR]; linarith [hS R]
      · rw [if_neg haR]; linarith [hc R haR]
    · push_neg at hc
      obtain ⟨R0, hR0, hlt⟩ := hc
      obtain ⟨T, haT, hT, hcond⟩ := h p hp a S haS hS
      refine ⟨T, fun R => ?_, by simpa [condG] using hcond⟩
      rw [hu, hu, if_neg haT]
      by_cases haR : a ∈ R
      · rw [if_pos haR]; linarith [hS R, hT R0 hR0]
      · rw [if_neg haR]; linarith [hT R haR]
  · refine ⟨S, fun R => ?_, by simpa [condG] using condG_self A a S⟩
    rw [hu, hu, if_neg haS]
    have : 0 ≤ (if a ∈ R then δ else 0) := by split_ifs <;> linarith
    linarith [hS R]

lemma all8 : ∀ S : Finset (Fin 3), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0,1} ∨
    S = {0,2} ∨ S = {1,2} ∨ S = {0,1,2} := by decide

end P2DTC

namespace P2DTC

lemma gsc_of2 (f : Valuation 3) (hf : NonnegativeValuation f) (A : Finset (Fin 3))
    (Dom : Fin 3 → Finset (Fin 3) → Finset (Fin 3) → Finset (Fin 3))
    (hD : ∀ a S R, a ∈ S → a ∉ R → a ∉ Dom a S R ∧ condG A a S (Dom a S R))
    (hineq : ∀ p : Price 3, priceNonnegative p → ∀ a S, a ∈ S → IsDemanded f p S →
      ∀ R, a ∉ R → buyerUtility f p R ≤ buyerUtility f p (Dom a S R)) : IsGSC f := by
  refine gsc_of f hf A fun p hp a S haS hS => ?_
  classical
  set C := (Finset.univ : Finset (Finset (Fin 3))).filter (fun T => a ∉ T ∧ condG A a S T)
  have hne : C.Nonempty := ⟨Dom a S ∅, by simpa [C] using hD a S ∅ haS (by simp)⟩
  obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image C (buyerUtility f p) hne
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hTC
  refine ⟨T, hTC.1, fun R hR => ?_, hTC.2⟩
  have hmem : Dom a S R ∈ C := by simpa [C] using hD a S R haS hR
  exact le_trans (hineq p hp a S haS hS R hR) (hTmax _ hmem)

end P2DTC

open P2DTC

def gB3 (S : Finset (Fin 3)) : ℕ :=
  if S = {0, 1} then 1 else if S = {0, 2} then 2 else if S = {0, 1, 2} then 2 else 0

def DomB3 (a : Fin 3) (S R : Finset (Fin 3)) : Finset (Fin 3) :=
  if a = 0 ∧ S = {0} ∧ R = {1} then ∅ else
  if a = 0 ∧ S = {0} ∧ R = {2} then ∅ else
  if a = 0 ∧ S = {0} ∧ R = {1, 2} then ∅ else
  if a = 0 ∧ S = {0, 1} ∧ R = {2} then ∅ else
  if a = 0 ∧ S = {0, 1} ∧ R = {1, 2} then ∅ else
  if a = 0 ∧ S = {0, 2} ∧ R = {1} then ∅ else
  if a = 0 ∧ S = {0, 2} ∧ R = {1, 2} then ∅ else
  if a = 1 ∧ S = {1} ∧ R = {0} then ∅ else
  if a = 1 ∧ S = {1} ∧ R = {0, 2} then ∅ else
  if a = 1 ∧ S = {1, 2} ∧ R = ∅ then {2} else
  if a = 1 ∧ S = {1, 2} ∧ R = {0} then {2} else
  if a = 1 ∧ S = {1, 2} ∧ R = {0, 2} then {2} else
  if a = 1 ∧ S = {0, 1, 2} ∧ R = ∅ then {0, 2} else
  if a = 1 ∧ S = {0, 1, 2} ∧ R = {0} then {0, 2} else
  if a = 2 ∧ S = {2} ∧ R = {0} then ∅ else
  if a = 2 ∧ S = {2} ∧ R = {0, 1} then ∅ else
  if a = 2 ∧ S = {1, 2} ∧ R = ∅ then {1} else
  if a = 2 ∧ S = {1, 2} ∧ R = {0} then {1} else
  if a = 2 ∧ S = {1, 2} ∧ R = {0, 1} then {1} else
  if a = 2 ∧ S = {0, 1, 2} ∧ R = ∅ then {1} else
  if a = 2 ∧ S = {0, 1, 2} ∧ R = {0} then {1} else
  R

lemma DomB3_ok : ∀ a S R, a ∈ S → a ∉ R → a ∉ DomB3 a S R ∧ condG {0} a S (DomB3 a S R) := by
  decide

theorem solution :
    ∃ f : Valuation 3, MonotoneValuation f ∧ IsGSC f ∧ ¬ IsSupermodular f ∧ ¬ IsUltra f := by
  refine ⟨fun S => (gB3 S : ℝ), (mono_iff _).2 (by decide), ?_,
    fun h => absurd ((sup_iff _).1 h) (by decide), fun h => absurd ((ultra_iff _).1 h) (by decide)⟩
  refine gsc_of2 _ (fun S => by positivity) {0} DomB3 DomB3_ok ?_
  intro p hp a S haS hS R hR
  have h1 := hS ∅; have h2 := hS {0}; have h3 := hS {1}; have h4 := hS {2}
  have h5 := hS {0,1}; have h6 := hS {0,2}; have h7 := hS {1,2}; have h8 := hS {0,1,2}
  have q0 := hp 0; have q1 := hp 1; have q2 := hp 2
  rcases all8 R with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  fin_cases a <;>
  rcases all8 S with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  simp (config := {decide := true}) [buyerUtility, bundleCost, gB3, DomB3, Finset.sum_insert] at haS hR h1 h2 h3 h4 h5 h6 h7 h8 ⊢ <;>
  linarith
