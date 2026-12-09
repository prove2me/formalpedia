-- Prove2me | solution 1 for GongMSD.cs_overhead_optimality_A4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T22:30:52.099363+00:00
-- url     : https://prove2.me/submissions/2bb94b63-4bd0-4a5a-ac6b-9d62f3af90f0

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators
namespace GongMSD

section iso


/-- The twisted pairing `(v, x) ↦ Σ_j v_j s_j x_j` as a bilinear map. -/
def a4Pair {F : Type*} [Field F] {P : Type*} [Fintype P] (s : P → F) : (P → F) →ₗ[F] (P → F) →ₗ[F] F :=
  LinearMap.mk₂ F (fun v x => ∑ j, v j * s j * x j)
    (fun v w x => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c v x => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun v x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c v x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring))

/-- Lemma A.3 of the paper: a subspace isotropic for `Σ_j x_j y_j s_j` with every `s_j ≠ 0` has
dimension at most half the number of coordinates. -/
theorem a4_iso {F : Type*} [Field F] {P : Type*} [Fintype P] (s : P → F) (hs : ∀ j, s j ≠ 0) (W : Submodule F (P → F))
    (hW : ∀ x ∈ W, ∀ y ∈ W, ∑ j, x j * s j * y j = 0) :
    2 * Module.finrank F W ≤ Fintype.card P := by
  classical
  let g : W →ₗ[F] W.dualAnnihilator :=
    LinearMap.codRestrict W.dualAnnihilator ((a4Pair s).domRestrict W) (fun w => by
      rw [Submodule.mem_dualAnnihilator]
      intro x hx
      exact hW w w.2 x hx)
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    funext j
    have h := congrArg (fun φ : W.dualAnnihilator => (φ : Module.Dual F (P → F)) (Pi.single j 1)) hw
    simp only [g, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, a4Pair,
      LinearMap.mk₂_apply, Submodule.coe_zero, LinearMap.zero_apply] at h
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at h
    simp only [Pi.single_eq_same, mul_one] at h
    simpa [hs j] using h
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fintype_fun_eq_card] at h2
  omega

/-- Lemma A.2 of the paper, by strong induction on the number of columns carrying `L`. -/
theorem a4_A2 {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Submodule F (ι → F)) :
    ∀ (n : ℕ) (cols : Finset ι), cols.card = n → ∀ L : Submodule F (ι → F),
      (∀ x ∈ L, ∀ i ∉ cols, x i = 0) → (∀ i ∈ cols, ∃ s ∈ S, s i ≠ 0) →
      (∀ x ∈ L, ∀ y ∈ L, ∀ s ∈ S, ∑ i, x i * y i * s i = 0) →
      2 * Module.finrank F L ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro cols hcard L hsupp hcov hT
  classical
  by_cases hne : cols.Nonempty
  swap
  · have hL : L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      funext i
      exact hsupp x hx i (by rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp)
    rw [hL, finrank_bot]; omega
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨s, hsS, hsi⟩ := hcov i0 hi0
  set P : Finset ι := cols.filter (fun i => s i ≠ 0) with hP
  have hPsub : P ⊆ cols := Finset.filter_subset _ _
  have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨hi0, hsi⟩⟩
  have hPn : P.card ≤ n := hcard ▸ Finset.card_le_card hPsub
  let R : (ι → F) →ₗ[F] (P → F) := LinearMap.funLeft F F (Subtype.val : P → ι)
  let f : L →ₗ[F] (P → F) := R.domRestrict L
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  -- the restricted part
  have hrange : 2 * Module.finrank F (LinearMap.range f) ≤ P.card := by
    have := a4_iso (fun j : P => s j.1) (fun j => (Finset.mem_filter.mp j.2).2)
      (LinearMap.range f) (by
        rintro x ⟨a, rfl⟩ y ⟨b, rfl⟩
        have hab := hT a a.2 b b.2 s hsS
        rw [← hab]
        simp only [f, R, LinearMap.domRestrict_apply, LinearMap.funLeft_apply]
        rw [Finset.sum_coe_sort P (fun i => (a : ι → F) i * s i * (b : ι → F) i)]
        rw [Finset.sum_subset (Finset.subset_univ P)]
        · exact Finset.sum_congr rfl (fun i _ => by ring)
        · intro i _ hiP
          by_cases hic : i ∈ cols
          · have : s i = 0 := by
              by_contra h; exact hiP (Finset.mem_filter.mpr ⟨hic, h⟩)
            simp [this]
          · simp [hsupp a a.2 i hic])
    simpa using this
  -- the kernel part
  let L0 : Submodule F (ι → F) := (LinearMap.ker f).map L.subtype
  have hL0 : Module.finrank F L0 = Module.finrank F (LinearMap.ker f) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L.subtype Subtype.val_injective _).symm
  have hL0le : L0 ≤ L := by
    rintro x ⟨a, _, rfl⟩; exact a.2
  have hcard' : (cols \ P).card = n - P.card := by
    rw [Finset.card_sdiff_of_subset hPsub, hcard]
  have hker := ih (n - P.card) (by omega) (cols \ P) hcard' L0
    (by
      rintro x ⟨a, ha, rfl⟩ i hi
      rw [Finset.mem_sdiff, not_and, not_not] at hi
      by_cases hic : i ∈ cols
      · have hiP := hi hic
        have := congrFun (LinearMap.mem_ker.mp ha) ⟨i, hiP⟩
        simpa [f, R] using this
      · exact hsupp a a.2 i hic)
    (fun i hi => hcov i (Finset.mem_sdiff.mp hi).1)
    (fun x hx y hy s' hs' => hT x (hL0le hx) y (hL0le hy) s' hs')
  omega

end iso

section main


theorem a4_span_zero {F : Type*} [Field F] {ι : Type*} [Fintype ι] {s : Set (ι → F)} (w : ι → F) (h : ∀ v ∈ s, ∑ i, v i * w i = 0) :
    ∀ x ∈ Submodule.span F s, ∑ i, x i * w i = 0 := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem v hv => exact h v hv
  | zero => simp
  | add a b _ _ ha hb => simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha, mul_zero]

/-- The trilinear overlap vanishes on (row, row, stabilizer). -/
theorem a4_tri {F : Type*} [Field F] {ι : Type*} [Fintype ι] {m : ℕ} (G : Fin m → ι → F) (k : ℕ) (h67 : ThreeOrth G k) :
    ∀ z ∈ stabSpace G k, ∀ x ∈ rowSpace G, ∀ y ∈ rowSpace G, ∑ i, x i * y i * z i = 0 := by
  intro z hz x hx y hy
  have hx' := a4_span_zero (s := Set.range G) (fun i => y i * z i) (by
    rintro _ ⟨a, rfl⟩
    have hy' := a4_span_zero (s := Set.range G) (fun i => G a i * z i) (by
      rintro _ ⟨b, rfl⟩
      have hz' := a4_span_zero (s := {v | ∃ c : Fin m, k ≤ c.val ∧ G c = v})
        (fun i => G a i * G b i) (by
          rintro _ ⟨c, hc, rfl⟩
          have := h67 a b c
          rw [if_neg (by rintro ⟨rfl, rfl, h⟩; omega)] at this
          rw [← this]; exact Finset.sum_congr rfl (fun i _ => by ring)) z hz
      rw [← hz']; exact Finset.sum_congr rfl (fun i _ => by ring)) y hy
    rw [← hy']; exact Finset.sum_congr rfl (fun i _ => by ring)) x hx
  rw [← hx']; exact Finset.sum_congr rfl (fun i _ => by ring)

theorem a4_hamming_single {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : hammingNorm (Pi.single i (1 : F) : ι → F) = 1 := by
  unfold hammingNorm
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Distance at least two: a column on which every stabilizer vanishes carries no logical row. -/
theorem a4_col {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (G : Fin m → ι → F) (k : ℕ) (hd : 2 ≤ zDistance G k) (i : ι)
    (hi : ∀ s ∈ stabSpace G k, s i = 0) (a : Fin m) : G a i = 0 := by
  by_contra hne
  have h1 : IsOrthTo (Pi.single i (1 : F)) (stabSpace G k) := by
    intro w hw; rw [single_dotProduct, one_mul]; exact hi w hw
  have h2 : ¬ IsOrthTo (Pi.single i (1 : F)) (rowSpace G) := by
    intro h
    have := h (G a) (Submodule.subset_span ⟨a, rfl⟩)
    rw [single_dotProduct, one_mul] at this
    exact hne this
  have hle : zDistance G k ≤ 1 := by
    unfold zDistance zDistanceOf
    refine iInf_le_of_le (Pi.single i 1) (iInf_le_of_le h1 (iInf_le_of_le h2 ?_))
    rw [a4_hamming_single]; simp
  have := hd.trans hle
  norm_num at this

theorem a4_eval {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → F) (i : ι) : ∑ j, x j * (Pi.single i (1 : F) : ι → F) j = x i := by
  simp [Pi.single_apply]

theorem a4_main {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (G : Fin m → ι → F) (k : ℕ) (hG : IsXGenerator G k) (h67 : ThreeOrth G k)
    (hd : 2 ≤ zDistance G k) :
    2 * k ≤ Fintype.card ι ∧
      ((∃ v ∈ stabSpace G k, ∀ i, v i ≠ 0) → 2 * k + 2 ≤ Fintype.card ι) := by
  classical
  obtain ⟨hk1, hkm, hli⟩ := hG
  set L : Submodule F (ι → F) := Submodule.span F (G '' {a | a.val < k}) with hLdef
  have hS : stabSpace G k = Submodule.span F (G '' {a | k ≤ a.val}) := by
    unfold stabSpace; congr 1
  have hLrow : L ≤ rowSpace G := Submodule.span_mono (Set.image_subset_range _ _)
  have hSrow : stabSpace G k ≤ rowSpace G := by
    rw [hS]; exact Submodule.span_mono (Set.image_subset_range _ _)
  have hdisj : Disjoint L (stabSpace G k) := by
    rw [hS]
    exact hli.disjoint_span_image (by
      rw [Set.disjoint_left]; intro a h1 h2; simp at h1 h2; omega)
  have hLk : Module.finrank F L = k := by
    have e : G '' {a | a.val < k} = Set.range (fun j : {a : Fin m // a.val < k} => G j.1) := by
      ext v; simp
    rw [hLdef, e, show (fun j : {a : Fin m // a.val < k} => G j.1) = G ∘ Subtype.val from rfl,
      finrank_span_eq_card (hli.comp _ Subtype.val_injective)]
    rw [Fintype.card_congr (β := Fin k)
      ⟨fun a => ⟨a.1.val, a.2⟩, fun j => ⟨⟨j.val, by omega⟩, j.2⟩, fun _ => rfl, fun _ => rfl⟩]
    exact Fintype.card_fin k
  have hT := a4_tri G k h67
  -- part 1
  set cols : Finset ι := Finset.univ.filter (fun i => ∃ s ∈ stabSpace G k, s i ≠ 0)
  have hsupp : ∀ x ∈ L, ∀ i ∉ cols, x i = 0 := by
    intro x hx i hi
    have hi' : ∀ s ∈ stabSpace G k, s i = 0 := by
      intro s hs; by_contra h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, h⟩)
    have := a4_span_zero (s := G '' {a | a.val < k}) (Pi.single i 1) (by
      rintro _ ⟨a, _, rfl⟩; rw [a4_eval]; exact a4_col G k hd i hi' a) x hx
    rwa [a4_eval] at this
  have h1 := a4_A2 (stabSpace G k) cols.card cols rfl L hsupp
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun x hx y hy s hs => hT s hs x (hLrow hx) y (hLrow hy))
  have hcols : cols.card ≤ Fintype.card ι := Finset.card_le_univ _
  refine ⟨by omega, ?_⟩
  -- part 2
  rintro ⟨s, hsS, hsfull⟩
  have hn : 0 < Fintype.card ι := by omega
  obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp hn
  have hs0 : s ≠ 0 := fun h => hsfull i0 (by rw [h]; rfl)
  have hsL : s ∉ L := fun h =>
    hs0 ((Submodule.disjoint_def.mp hdisj) s h hsS)
  let W : Submodule F (ι → F) := L ⊔ Submodule.span F {s}
  have hinf : L ⊓ Submodule.span F {s} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxL, hxs⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxs
    rw [Submodule.mem_bot]
    by_contra hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hc (zero_smul _ _)
    apply hsL
    have := L.smul_mem c⁻¹ hxL
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have hW : Module.finrank F W = k + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F {s})
    rw [hinf, finrank_bot, finrank_span_singleton hs0, hLk] at this
    omega
  have hWrow : W ≤ rowSpace G := sup_le hLrow
    (Submodule.span_le.mpr (by rintro _ rfl; exact hSrow hsS))
  have h2 := a4_iso s hsfull W (fun x hx y hy => by
    rw [← hT s hsS x (hWrow hx) y (hWrow hy)]
    exact Finset.sum_congr rfl (fun i _ => by ring))
  omega

end main

end GongMSD

theorem solution {m n : ℕ} (G : Fin m → Fin n → GongMSD.BinField 2) (k : ℕ)
    (hG : GongMSD.IsXGenerator G k) (h67 : GongMSD.ThreeOrth G k) (hd : 2 ≤ GongMSD.zDistance G k) :
    2 * k ≤ n ∧ ((∃ v ∈ GongMSD.stabSpace G k, ∀ i, v i ≠ 0) → 2 * k + 2 ≤ n) := by
  have h := GongMSD.a4_main G k hG h67 hd
  rw [Fintype.card_fin] at h
  exact h
