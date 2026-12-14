-- Prove2me | solution 1 for IntersubjGPT.proposition_S_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:01:31.952862+00:00
-- url     : https://prove2.me/submissions/b2554e2e-c582-47ba-b872-75942f351392

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem

open IntersubjGPT

namespace P2M_ed788cfb

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

lemma aff_add {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f + g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.add_apply]
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

lemma aff_sub {f g : S → ℝ} (hf : IsAffineOn S f) (hg : IsAffineOn S g) :
    IsAffineOn S (f - g) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.sub_apply]
  rw [hf s t r θ h0 h1 hr, hg s t r θ h0 h1 hr]; ring

lemma aff_smul (c : ℝ) {f : S → ℝ} (hf : IsAffineOn S f) : IsAffineOn S (c • f) := by
  intro s t r θ h0 h1 hr
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf s t r θ h0 h1 hr]; ring

lemma aff_zero : IsAffineOn S (0 : S → ℝ) := by
  intro s t r θ _ _ _
  simp

lemma aff_one : IsAffineOn S (1 : S → ℝ) := by
  intro s t r θ _ _ _
  simp

lemma aff_sum {ι : Type*} (s : Finset ι) (f : ι → S → ℝ) (hf : ∀ i ∈ s, IsAffineOn S (f i)) :
    IsAffineOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (aff_zero (S := S))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact aff_add (hf a (mem_insert_self _ _)) (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma eff_mk {f : S → ℝ} (h1 : IsAffineOn S f) (h2 : ∀ s, 0 ≤ f s) (h3 : ∀ s, f s ≤ 1) :
    f ∈ effects S :=
  ⟨h1, fun s => h2 s, fun s => h3 s⟩

lemma eff_nonneg {f : S → ℝ} (h : f ∈ effects S) (s : S) : 0 ≤ f s := h.2.1 s

lemma eff_le_one {f : S → ℝ} (h : f ∈ effects S) (s : S) : f s ≤ 1 := h.2.2 s

lemma eff_zero : (0 : S → ℝ) ∈ effects S :=
  eff_mk aff_zero (fun _ => le_rfl) (fun _ => zero_le_one)

lemma eff_sub {a b : S → ℝ} (ha : a ∈ effects S) (hb : b ∈ effects S) (hba : b ≤ a) :
    a - b ∈ effects S :=
  eff_mk (aff_sub ha.1 hb.1) (fun s => by simp only [Pi.sub_apply]; linarith [hba s])
    (fun s => by simp only [Pi.sub_apply]; linarith [eff_le_one ha s, eff_nonneg hb s])

lemma eff_one_sub {a : S → ℝ} (ha : a ∈ effects S) : 1 - a ∈ effects S :=
  eff_mk (aff_sub aff_one ha.1)
    (fun s => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [eff_le_one ha s])
    (fun s => by simp only [Pi.sub_apply, Pi.one_apply]; linarith [eff_nonneg ha s])

lemma eff_convex {a b : S → ℝ} (ha : a ∈ effects S) (hb : b ∈ effects S) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t • a + (1 - t) • b ∈ effects S :=
  eff_mk (aff_add (aff_smul t ha.1) (aff_smul (1 - t) hb.1))
    (fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ht0 (eff_nonneg ha s), mul_nonneg (sub_nonneg.mpr ht1) (eff_nonneg hb s)])
    (fun s => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (eff_le_one ha s)),
        mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (eff_le_one hb s))])

section Meas

variable {X : Type*} [Fintype X]

lemma meas_sum_apply {A : X → S → ℝ} (hA : A ∈ Meas (effects S) 1 X) (s : S) :
    ∑ x, A x s = 1 := by
  have := congrFun hA.2 s
  simpa [Finset.sum_apply] using this

lemma meas_pair {A : X → S → ℝ} (hA : A ∈ Meas (effects S) 1 X) {x y : X} (hxy : x ≠ y)
    (s : S) : A x s + A y s ≤ 1 := by
  classical
  have h1 : ∑ i ∈ ({x, y} : Finset X), A i s = A x s + A y s := Finset.sum_pair hxy
  rw [← meas_sum_apply hA s, ← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => eff_nonneg (hA.1 i) s)

lemma jm_le_left {Y : Type*} [Fintype Y] {A : X → S → ℝ} {B : Y → S → ℝ} {C : X × Y → S → ℝ}
    (hC : C ∈ JM (effects S) 1 A B) (x : X) (y : Y) : C (x, y) ≤ A x := by
  rw [← hC.2.1 x]
  exact Finset.single_le_sum (f := fun y' => C (x, y')) (fun i _ => (hC.1.1 (x, i)).2.1)
    (Finset.mem_univ y)

lemma jm_le_right {Y : Type*} [Fintype Y] {A : X → S → ℝ} {B : Y → S → ℝ} {C : X × Y → S → ℝ}
    (hC : C ∈ JM (effects S) 1 A B) (x : X) (y : Y) : C (x, y) ≤ B y := by
  rw [← hC.2.2 y]
  exact Finset.single_le_sum (f := fun x' => C (x', y)) (fun i _ => (hC.1.1 (i, y)).2.1)
    (Finset.mem_univ x)

lemma row_ineq {Y : Type*} [Fintype Y] (f : X → Y → ℝ) (hf : ∀ a b, 0 ≤ f a b) (x : X) (y : Y) :
    ∑ y', f x y' + ∑ x', f x' y - f x y ≤ ∑ x', ∑ y', f x' y' := by
  classical
  have e1 : ∑ x', ∑ y', f x' y' = ∑ y', f x y' + ∑ x' ∈ Finset.univ.erase x, ∑ y', f x' y' :=
    (Finset.add_sum_erase _ (fun x' => ∑ y', f x' y') (Finset.mem_univ x)).symm
  have e2 : ∑ x', f x' y = f x y + ∑ x' ∈ Finset.univ.erase x, f x' y :=
    (Finset.add_sum_erase _ (fun x' => f x' y) (Finset.mem_univ x)).symm
  have h3 : ∑ x' ∈ Finset.univ.erase x, f x' y ≤ ∑ x' ∈ Finset.univ.erase x, ∑ y', f x' y' :=
    Finset.sum_le_sum (fun x' _ =>
      Finset.single_le_sum (f := fun b => f x' b) (fun b _ => hf x' b) (Finset.mem_univ y))
  rw [e1, e2]
  linarith

/-- Part (i): joint measurements of an α- and a β-intersubjective measurement are
`(α + β - 1)`-intersubjective. -/
theorem jm_intersubj {Y : Type*} [Fintype Y] (A : X → S → ℝ) (B : Y → S → ℝ) (α β : ℝ)
    (hA : A ∈ Meas (effects S) 1 X) (hB : B ∈ Meas (effects S) 1 Y)
    (hαA : IsAlphaIntersubjective (effects S) 1 α A)
    (hβB : IsAlphaIntersubjective (effects S) 1 β B)
    (C : X × Y → S → ℝ) (hC : C ∈ JM (effects S) 1 A B) :
    IsAlphaIntersubjective (effects S) 1 (α + β - 1) C := by
  classical
  intro D hD
  obtain ⟨⟨hDeff, hDsum⟩, hDrow, hDcol⟩ := hD
  obtain ⟨⟨hCeff, hCsum⟩, hCrow, hCcol⟩ := hC
  have hDrow' : ∀ x y, ∑ x', ∑ y', D ((x, y), (x', y')) = C (x, y) := by
    intro x y; rw [← hDrow (x, y), Fintype.sum_prod_type]
  have hDcol' : ∀ x' y', ∑ x, ∑ y, D ((x, y), (x', y')) = C (x', y') := by
    intro x' y'; rw [← hDcol (x', y'), Fintype.sum_prod_type]
  -- the marginal joint measurement on `X × X`
  obtain ⟨DA, hDA⟩ : ∃ DA : X × X → S → ℝ,
      ∀ x x', DA (x, x') = ∑ y, ∑ y', D ((x, y), (x', y')) :=
    ⟨fun q => ∑ y, ∑ y', D ((q.1, y), (q.2, y')), fun _ _ => rfl⟩
  have hDArow : ∀ x, ∑ x', DA (x, x') = A x := by
    intro x
    simp only [hDA]
    have : ∑ x', ∑ y, ∑ y', D ((x, y), (x', y')) = ∑ y, ∑ x', ∑ y', D ((x, y), (x', y')) :=
      Finset.sum_comm
    rw [this]
    simp only [hDrow']
    exact hCrow x
  have hDAcol : ∀ x', ∑ x, DA (x, x') = A x' := by
    intro x'
    simp only [hDA]
    have : ∑ x, ∑ y, ∑ y', D ((x, y), (x', y')) = ∑ y', ∑ x, ∑ y, D ((x, y), (x', y')) := by
      calc ∑ x, ∑ y, ∑ y', D ((x, y), (x', y')) = ∑ x, ∑ y', ∑ y, D ((x, y), (x', y')) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ y', ∑ x, ∑ y, D ((x, y), (x', y')) := Finset.sum_comm
    rw [this]
    simp only [hDcol']
    exact hCrow x'
  have hDAnn : ∀ x x', 0 ≤ DA (x, x') := by
    intro x x'
    rw [hDA]
    exact Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun y' _ => (hDeff _).2.1))
  have hDAeff : ∀ q, DA q ∈ effects S := by
    rintro ⟨x, x'⟩
    have hle : DA (x, x') ≤ A x := by
      rw [← hDArow x]
      exact Finset.single_le_sum (f := fun x'' => DA (x, x'')) (fun i _ => hDAnn x i)
        (Finset.mem_univ x')
    refine eff_mk ?_ (fun s => hDAnn x x' s) (fun s => le_trans (hle s) (eff_le_one (hA.1 x) s))
    rw [hDA]
    exact aff_sum _ _ (fun y _ => aff_sum _ _ (fun y' _ => (hDeff _).1))
  have hDAJM : DA ∈ JM (effects S) 1 A A := by
    refine ⟨⟨hDAeff, ?_⟩, hDArow, hDAcol⟩
    rw [Fintype.sum_prod_type]
    simp only [hDArow]
    exact hA.2
  -- the marginal joint measurement on `Y × Y`
  obtain ⟨DB, hDB⟩ : ∃ DB : Y × Y → S → ℝ,
      ∀ y y', DB (y, y') = ∑ x, ∑ x', D ((x, y), (x', y')) :=
    ⟨fun q => ∑ x, ∑ x', D ((x, q.1), (x', q.2)), fun _ _ => rfl⟩
  have hDBrow : ∀ y, ∑ y', DB (y, y') = B y := by
    intro y
    simp only [hDB]
    have : ∑ y', ∑ x, ∑ x', D ((x, y), (x', y')) = ∑ x, ∑ x', ∑ y', D ((x, y), (x', y')) := by
      calc ∑ y', ∑ x, ∑ x', D ((x, y), (x', y')) = ∑ x, ∑ y', ∑ x', D ((x, y), (x', y')) :=
            Finset.sum_comm
        _ = ∑ x, ∑ x', ∑ y', D ((x, y), (x', y')) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    rw [this]
    simp only [hDrow']
    exact hCcol y
  have hDBcol : ∀ y', ∑ y, DB (y, y') = B y' := by
    intro y'
    simp only [hDB]
    have : ∑ y, ∑ x, ∑ x', D ((x, y), (x', y')) = ∑ x', ∑ x, ∑ y, D ((x, y), (x', y')) := by
      calc ∑ y, ∑ x, ∑ x', D ((x, y), (x', y')) = ∑ x, ∑ y, ∑ x', D ((x, y), (x', y')) :=
            Finset.sum_comm
        _ = ∑ x, ∑ x', ∑ y, D ((x, y), (x', y')) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
        _ = ∑ x', ∑ x, ∑ y, D ((x, y), (x', y')) := Finset.sum_comm
    rw [this]
    simp only [hDcol']
    exact hCcol y'
  have hDBnn : ∀ y y', 0 ≤ DB (y, y') := by
    intro y y'
    rw [hDB]
    exact Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun x' _ => (hDeff _).2.1))
  have hDBeff : ∀ q, DB q ∈ effects S := by
    rintro ⟨y, y'⟩
    have hle : DB (y, y') ≤ B y := by
      rw [← hDBrow y]
      exact Finset.single_le_sum (f := fun y'' => DB (y, y'')) (fun i _ => hDBnn y i)
        (Finset.mem_univ y')
    refine eff_mk ?_ (fun s => hDBnn y y' s) (fun s => le_trans (hle s) (eff_le_one (hB.1 y) s))
    rw [hDB]
    exact aff_sum _ _ (fun x _ => aff_sum _ _ (fun x' _ => (hDeff _).1))
  have hDBJM : DB ∈ JM (effects S) 1 B B := by
    refine ⟨⟨hDBeff, ?_⟩, hDBrow, hDBcol⟩
    rw [Fintype.sum_prod_type]
    simp only [hDBrow]
    exact hB.2
  -- combine pointwise
  have h1 := hαA DA hDAJM
  have h2 := hβB DB hDBJM
  intro s
  have h1s := h1 s
  have h2s := h2 s
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply, hDA, hDB]
    at h1s h2s ⊢
  rw [Fintype.sum_prod_type]
  have hrow_s : ∀ x y, ∑ y', D ((x, y), (x, y')) s + ∑ x', D ((x, y), (x', y)) s
      - D ((x, y), (x, y)) s ≤ C (x, y) s := by
    intro x y
    have := row_ineq (fun x' y' => D ((x, y), (x', y')) s) (fun a b => (hDeff _).2.1 s) x y
    have e := congrFun (hDrow' x y) s
    simp only [Finset.sum_apply] at e
    rw [← e]
    exact this
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset X)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset Y)) => hrow_s x y))
  have hCs : ∑ x, ∑ y, C (x, y) s = 1 := by
    have := congrFun hCsum s
    simp only [Finset.sum_apply, Pi.one_apply] at this
    rw [← this, Fintype.sum_prod_type]
  rw [hCs] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hQ : ∑ y, ∑ x, ∑ x', D ((x, y), (x', y)) s = ∑ x, ∑ y, ∑ x', D ((x, y), (x', y)) s :=
    Finset.sum_comm
  linarith

lemma mixture_meas (A B : X → S → ℝ) (hA : A ∈ Meas (effects S) 1 X)
    (hB : B ∈ Meas (effects S) 1 X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    mixture t A B ∈ Meas (effects S) 1 X := by
  refine ⟨fun x => eff_convex (hA.1 x) (hB.1 x) ht0 ht1, ?_⟩
  simp only [mixture]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hA.2, hB.2]
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  ring

/-- Part (ii), contrapositive form, plain version. -/
theorem mixture_intersubj (A B : X → S → ℝ) (hA : A ∈ Meas (effects S) 1 X)
    (hB : B ∈ Meas (effects S) 1 X) {t : ℝ} (α : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hC : IsAlphaIntersubjective (effects S) 1 (1 - t * (1 - α)) (mixture t A B)) :
    IsAlphaIntersubjective (effects S) 1 α A := by
  classical
  intro J hJ
  obtain ⟨⟨hJeff, hJsum⟩, hJrow, hJcol⟩ := hJ
  obtain ⟨K, hK⟩ : ∃ K : X × X → S → ℝ,
      ∀ p, K p = t • J p + (1 - t) • (if p.1 = p.2 then B p.1 else 0) :=
    ⟨fun p => t • J p + (1 - t) • (if p.1 = p.2 then B p.1 else 0), fun _ => rfl⟩
  have hKrow : ∀ x, ∑ x', K (x, x') = mixture t A B x := by
    intro x
    simp only [hK, Finset.sum_add_distrib, ← Finset.smul_sum, mixture]
    rw [hJrow x]
    simp [Finset.sum_ite_eq]
  have hKcol : ∀ x', ∑ x, K (x, x') = mixture t A B x' := by
    intro x'
    simp only [hK, Finset.sum_add_distrib, ← Finset.smul_sum, mixture]
    rw [hJcol x']
    simp [Finset.sum_ite_eq']
  have hKeff : ∀ p, K p ∈ effects S := by
    intro p
    rw [hK]
    refine eff_convex (hJeff p) ?_ ht0.le ht1
    split_ifs
    · exact hB.1 _
    · exact eff_zero
  have hKJM : K ∈ JM (effects S) 1 (mixture t A B) (mixture t A B) := by
    refine ⟨⟨hKeff, ?_⟩, hKrow, hKcol⟩
    rw [Fintype.sum_prod_type]
    simp only [hKrow]
    exact (mixture_meas A B hA hB ht0.le ht1).2
  have hd := hC K hKJM
  have hdiag : ∑ x, K (x, x) = t • ∑ x, J (x, x) + (1 - t) • ∑ x, B x := by
    simp only [hK, Finset.sum_add_distrib, ← Finset.smul_sum]
    simp
  rw [hdiag, hB.2] at hd
  intro s
  have hds := hd s
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.add_apply] at hds ⊢
  have : t * α ≤ t * (∑ x, J (x, x)) s := by linarith
  exact le_of_mul_le_mul_left this ht0

/-- Part (ii), contrapositive form, complete version. -/
theorem mixture_complete (A B : X → S → ℝ) (_hA : A ∈ Meas (effects S) 1 X)
    (hB : B ∈ Meas (effects S) 1 X) {t : ℝ} (α : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hC : IsCompletelyAlphaIntersubjective (effects S) 1 (1 - t * (1 - α)) (mixture t A B)) :
    IsCompletelyAlphaIntersubjective (effects S) 1 α A := by
  intro Y _ _ A' hA' hcg
  obtain ⟨π, hπ⟩ := hcg
  obtain ⟨B', hB'⟩ : ∃ B' : Y → S → ℝ,
      ∀ y, B' y = ∑ x ∈ Finset.univ.filter (fun x => π x = y), B x :=
    ⟨fun y => ∑ x ∈ Finset.univ.filter (fun x => π x = y), B x, fun _ => rfl⟩
  have hB'sum : ∑ y, B' y = 1 := by
    simp only [hB']
    rw [Finset.sum_fiberwise]
    exact hB.2
  have hnn : ∀ y, 0 ≤ B' y := by
    intro y; rw [hB']; exact Finset.sum_nonneg (fun x _ => (hB.1 x).2.1)
  have hB'meas : B' ∈ Meas (effects S) 1 Y := by
    refine ⟨fun y => ?_, hB'sum⟩
    refine eff_mk ?_ (fun s => hnn y s) (fun s => ?_)
    · rw [hB']; exact aff_sum _ _ (fun x _ => (hB.1 x).1)
    · have : B' y ≤ ∑ y', B' y' := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ y)
      rw [hB'sum] at this
      exact this s
  have hcgC : IsCoarseGraining (mixture t A B) (mixture t A' B') := by
    refine ⟨π, fun y => ?_⟩
    simp only [mixture]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hπ y, hB' y]
  have hmeas := mixture_meas A' B' hA' hB'meas ht0.le ht1
  have := hC Y (mixture t A' B') hmeas hcgC
  exact mixture_intersubj A' B' hA' hB'meas α ht0 ht1 this

end Meas

end P2M_ed788cfb

open P2M_ed788cfb in
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X Y : Type*} [Fintype X] [Fintype Y] :
    (∀ (A : X → Sys.S → ℝ) (B : Y → Sys.S → ℝ) (α β : ℝ),
        A ∈ Meas (effects Sys.S) 1 X → B ∈ Meas (effects Sys.S) 1 Y →
        IsAlphaIntersubjective (effects Sys.S) 1 α A → IsAlphaIntersubjective (effects Sys.S) 1 β B →
        ∀ C ∈ JM (effects Sys.S) 1 A B, IsAlphaIntersubjective (effects Sys.S) 1 (α + β - 1) C) ∧
      (∀ (A B : X → Sys.S → ℝ) (t α : ℝ),
        A ∈ Meas (effects Sys.S) 1 X → B ∈ Meas (effects Sys.S) 1 X → 0 < t → t ≤ 1 →
        (¬ IsAlphaIntersubjective (effects Sys.S) 1 α A →
            ¬ IsAlphaIntersubjective (effects Sys.S) 1 (1 - t * (1 - α)) (mixture t A B)) ∧
          (¬ IsCompletelyAlphaIntersubjective (effects Sys.S) 1 α A →
            ¬ IsCompletelyAlphaIntersubjective (effects Sys.S) 1 (1 - t * (1 - α)) (mixture t A B))) := by
  refine ⟨fun A B α β hA hB hαA hβB C hC => jm_intersubj A B α β hA hB hαA hβB C hC, ?_⟩
  intro A B t α hA hB ht0 ht1
  exact ⟨fun hn hC => hn (mixture_intersubj A B hA hB α ht0 ht1 hC),
    fun hn hC => hn (mixture_complete A B hA hB α ht0 ht1 hC)⟩
