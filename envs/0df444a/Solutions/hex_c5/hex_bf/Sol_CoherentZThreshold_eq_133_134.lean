-- Prove2me | solution 1 for CoherentZThreshold.eq_133_134
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:10:02.173134+00:00
-- url     : https://prove2.me/submissions/356896c6-b657-4db7-bf86-a02460f3798c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer
import Theorems.hex_1f.hex_27.Thm_CoherentZThreshold_lemma_8
import Theorems.hex_22.hex_b2.Thm_CoherentZThreshold_eq_116
import Theorems.hex_eb.hex_24.Thm_RandKSATSample_Main_theorem_2_1

open Matrix Filter Topology
open CoherentZThreshold

namespace E133

variable {n : ℕ}

theorem inc_symm {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ γ' : Polymer H)
    (h : Incompatible H γ γ') : Incompatible H γ' γ := by
  unfold Incompatible at h ⊢
  intro ⟨hd, hna⟩
  apply h
  refine ⟨hd.symm, fun ha => hna ?_⟩
  obtain ⟨j, hj, j', hj', hA⟩ := ha
  exact ⟨j', hj', j, hj, hA.symm⟩

theorem inc_refl {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (γ : Polymer H) : Incompatible H γ γ := by
  unfold Incompatible
  intro ⟨hd, _⟩
  obtain ⟨v, hv⟩ := γ.2.1
  exact Finset.disjoint_left.mp hd hv hv

theorem tan_le (θ : Fin n → ℝ) (j : Fin n) : |Real.tan (2 * θ j)| ≤ deltaMax θ := by
  unfold deltaMax
  exact le_ciSup (Set.finite_range (fun j => |Real.tan (2 * θ j)|)).bddAbove j

theorem act_le {mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (b : ℝ) (hb : 0 < b) (α μ : F2Vec k)
    (γ : Finset (Fin n)) (x : F2Vec mX) : ‖activity C θ α μ γ x‖ ≤ zMaj θ b γ := by
  have hdm0 : 0 ≤ deltaMax θ := by
    unfold deltaMax
    exact Real.iSup_nonneg (fun j => abs_nonneg _)
  unfold activity zMaj
  rw [norm_prod]
  have hterm : ∀ j ∈ γ, ‖Complex.I * (Real.tan (2 * θ j) : ℂ) * sgn ((α ᵥ* C.OX) j) * (Iind C μ j x : ℂ)‖ ≤
      deltaMax θ := by
    intro j _
    have h1 : ‖sgn ((α ᵥ* C.OX) j)‖ = 1 := by unfold sgn; split_ifs <;> simp
    have h2 : ‖(Iind C μ j x : ℂ)‖ ≤ 1 := by unfold Iind; split_ifs <;> simp
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, h1, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    calc |Real.tan (2 * θ j)| * ‖(Iind C μ j x : ℂ)‖ ≤ |Real.tan (2 * θ j)| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |Real.tan (2 * θ j)| := mul_one _
      _ ≤ deltaMax θ := tan_le θ j
  calc ∏ j ∈ γ, ‖Complex.I * (Real.tan (2 * θ j) : ℂ) * sgn ((α ᵥ* C.OX) j) * (Iind C μ j x : ℂ)‖
      ≤ ∏ j ∈ γ, deltaMax θ := Finset.prod_le_prod (fun j _ => norm_nonneg _) hterm
    _ = deltaMax θ ^ γ.card := Finset.prod_const _
    _ ≤ (deltaMax θ * Real.exp b) ^ γ.card := by
        apply pow_le_pow_left₀ hdm0
        have : 1 ≤ Real.exp b := Real.one_le_exp hb.le
        nlinarith

end E133

open E133 in
theorem solution {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b)
    (h128 : xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1)) :
    (∀ (α μ : F2Vec k) (x : F2Vec mX),
      Summable (fun Γ : RandKSATSample.Main.ClusterLabel (Polymer C.HX) =>
        ‖RandKSATSample.Main.clusterTerm (Incompatible C.HX)
          (fun γ => activity C θ α μ γ.1 x) Γ‖) ∧
      Xi C θ α μ x = Complex.exp (clusterL C θ α μ x)) ∧
    Summable (clusterAbsTerm C.HX (fun γ => zMaj θ b γ.1)) ∧
    (∀ γ₁ : Polymer C.HX, Summable (fun ℓ' : ℕ =>
      RandKSATSample.Main.pinnedTerm (Incompatible C.HX) (fun γ => zMaj θ b γ.1) γ₁ ℓ')) ∧
    ∑' Γ, clusterAbsTerm C.HX (fun γ => zMaj θ b γ.1) Γ ≤
      ∑ γ₁ : Polymer C.HX, zMaj θ b γ₁.1 *
        ∑' ℓ' : ℕ, RandKSATSample.Main.pinnedTerm (Incompatible C.HX) (fun γ => zMaj θ b γ.1) γ₁ ℓ' ∧
    ∑ γ₁ : Polymer C.HX, zMaj θ b γ₁.1 *
        ∑' ℓ' : ℕ, RandKSATSample.Main.pinnedTerm (Incompatible C.HX) (fun γ => zMaj θ b γ.1) γ₁ ℓ' ≤
      ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) ∧
    ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) ≤
      (n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b)) := by
  classical
  have hdm0 : 0 ≤ deltaMax θ := by
    unfold deltaMax
    exact Real.iSup_nonneg (fun j => abs_nonneg _)
  set u : Polymer C.HX → ℝ := fun γ => zMaj θ b γ.1 with hudef
  have hu : ∀ γ, 0 ≤ u γ := by intro γ; simp only [hudef]; unfold zMaj; positivity
  have hL8 := (CoherentZThreshold.lemma_8 C θ hθ Δ hΔ hdeg b hb).2 h128
  have KP := fun (w : Polymer C.HX → ℂ) (hwu : ∀ γ, ‖w γ‖ ≤ u γ) =>
    RandKSATSample.Main.theorem_2_1 (Incompatible C.HX) (inc_symm C.HX) (inc_refl C.HX) w u hu hwu
      (fun γ => (γ.1.card : ℝ)) (fun γ => Nat.cast_nonneg _) hL8.1
  have hwu0 : ∀ γ, ‖((u γ : ℝ) : ℂ)‖ ≤ u γ := fun γ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu γ)]
  obtain ⟨hS0, _, _, hpin⟩ := KP (fun γ => ((u γ : ℝ) : ℂ)) hwu0
  have hT : ∀ Γ : RandKSATSample.Main.ClusterLabel (Polymer C.HX),
      ‖RandKSATSample.Main.clusterTerm (Incompatible C.HX) (fun γ => ((u γ : ℝ) : ℂ)) Γ‖ =
        clusterAbsTerm C.HX u Γ := by
    intro Γ
    unfold RandKSATSample.Main.clusterTerm clusterAbsTerm
    rw [norm_mul, norm_div, norm_prod]
    have e1 : ‖((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℂ)‖ =
        |((RandKSATSample.Main.ursell (Incompatible C.HX) Γ.2 : ℤ) : ℝ)| := by
      rw [Complex.norm_intCast]
    have e2 : ‖(((Γ.1 + 1).factorial : ℕ) : ℂ)‖ = (((Γ.1 + 1).factorial : ℕ) : ℝ) := by
      rw [Complex.norm_natCast]
    rw [e1, e2]
    have e3 : ∀ i, ‖((u (Γ.2 i) : ℝ) : ℂ)‖ = u (Γ.2 i) := fun i => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu _)]
    simp only [e3]
    ring
  have hS : Summable (clusterAbsTerm C.HX u) := by
    have := hS0
    simp only [hT] at this
    exact this
  refine ⟨fun α μ x => ?_, hS, fun γ₁ => (hpin γ₁).1, ?_, ?_, hL8.2⟩
  · obtain ⟨h1, h2, _, _⟩ := KP (fun γ => activity C θ α μ γ.1 x) (fun γ => act_le C θ b hb α μ γ.1 x)
    refine ⟨h1, ?_⟩
    rw [(eq_116 C θ hθ).2.2 α μ x]
    unfold polymerPartition clusterL
    exact h2.symm
  · have hfib : ∀ ℓ' : ℕ, Summable (fun f : Fin (ℓ' + 1) → Polymer C.HX => clusterAbsTerm C.HX u ⟨ℓ', f⟩) :=
      fun ℓ' => (hasSum_fintype _).summable
    rw [hS.tsum_sigma' hfib]
    simp_rw [tsum_fintype]
    have hR : ∑ γ₁ : Polymer C.HX, u γ₁ * ∑' ℓ' : ℕ, RandKSATSample.Main.pinnedTerm (Incompatible C.HX) u γ₁ ℓ' =
        ∑' ℓ' : ℕ, ∑ γ₁ : Polymer C.HX, u γ₁ * RandKSATSample.Main.pinnedTerm (Incompatible C.HX) u γ₁ ℓ' := by
      rw [Summable.tsum_finsetSum (fun γ₁ _ => ((hpin γ₁).1.mul_left (u γ₁)))]
      refine Finset.sum_congr rfl (fun γ₁ _ => ?_)
      rw [tsum_mul_left]
    rw [hR]
    have hsumL : Summable (fun ℓ' : ℕ => ∑ f : Fin (ℓ' + 1) → Polymer C.HX, clusterAbsTerm C.HX u ⟨ℓ', f⟩) := by
      have := hS.sigma
      simpa [tsum_fintype] using this
    have hsumR : Summable (fun ℓ' : ℕ => ∑ γ₁ : Polymer C.HX,
        u γ₁ * RandKSATSample.Main.pinnedTerm (Incompatible C.HX) u γ₁ ℓ') :=
      summable_sum (fun γ₁ _ => (hpin γ₁).1.mul_left (u γ₁))
    refine Summable.tsum_le_tsum (fun ℓ' => ?_) hsumL hsumR
    -- termwise comparison
    set g : (Fin (ℓ' + 1) → Polymer C.HX) → ℝ := fun f => clusterAbsTerm C.HX u ⟨ℓ', f⟩ with hg
    have e1 : ∑ f : Fin (ℓ' + 1) → Polymer C.HX, g f =
        ∑ γ₁ : Polymer C.HX, ∑ tail : Fin ℓ' → Polymer C.HX, g (Fin.cons γ₁ tail) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Polymer C.HX)) _ _ (fun p => rfl)).symm
    rw [e1]
    apply Finset.sum_le_sum
    intro γ₁ _
    unfold RandKSATSample.Main.pinnedTerm
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro tail _
    simp only [hg]
    unfold clusterAbsTerm
    simp only
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hf1 : (1 / ((ℓ' + 1).factorial : ℝ)) ≤ 1 / (ℓ'.factorial : ℝ) := by
      apply one_div_le_one_div_of_le (by exact_mod_cast Nat.factorial_pos ℓ')
      exact_mod_cast Nat.factorial_le (Nat.le_succ ℓ')
    have hprod : 0 ≤ ∏ i : Fin ℓ', u (tail i) := Finset.prod_nonneg (fun i _ => hu _)
    have habs : 0 ≤ |((RandKSATSample.Main.ursell (Incompatible C.HX)
        (Fin.cons γ₁ tail : Fin (ℓ' + 1) → Polymer C.HX) : ℤ) : ℝ)| := abs_nonneg _
    have hu1 := hu γ₁
    calc 1 / ((ℓ' + 1).factorial : ℝ) * |((RandKSATSample.Main.ursell (Incompatible C.HX)
          (Fin.cons γ₁ tail : Fin (ℓ' + 1) → Polymer C.HX) : ℤ) : ℝ)| * (u γ₁ * ∏ i : Fin ℓ', u (tail i))
        ≤ 1 / (ℓ'.factorial : ℝ) * |((RandKSATSample.Main.ursell (Incompatible C.HX)
          (Fin.cons γ₁ tail : Fin (ℓ' + 1) → Polymer C.HX) : ℤ) : ℝ)| * (u γ₁ * ∏ i : Fin ℓ', u (tail i)) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hu1 hprod)
          exact mul_le_mul_of_nonneg_right hf1 habs
      _ = u γ₁ * (1 / (ℓ'.factorial : ℝ) * (|((RandKSATSample.Main.ursell (Incompatible C.HX)
          (Fin.cons γ₁ tail : Fin (ℓ' + 1) → Polymer C.HX) : ℤ) : ℝ)| * ∏ i : Fin ℓ', u (tail i))) := by ring
  · apply Finset.sum_le_sum
    intro γ _
    exact mul_le_mul_of_nonneg_left (hpin γ).2 (hu γ)
