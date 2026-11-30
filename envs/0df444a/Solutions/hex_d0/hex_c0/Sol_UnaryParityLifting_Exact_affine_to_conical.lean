-- Prove2me | solution 1 for UnaryParityLifting.Exact.affine_to_conical
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:31.166708+00:00
-- url     : https://prove2.me/submissions/5385f5d2-c4f1-485d-8396-c500d4b6031c

import Mathlib
import Definitions.hex_81.hex_39.Def_UnaryParityLifting_Exact_affineIndicators
import Definitions.hex_45.hex_41.Def_UnaryParityLifting_Exact_averaging
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff
import Theorems.hex_b2.hex_cc.Thm_UnaryParityLifting_Exact_preimage_sampler
import Theorems.hex_fb.hex_62.Thm_UnaryParityLifting_Exact_Aux_average_eq_sampled
import Theorems.hex_68.hex_0e.Thm_UnaryParityLifting_Exact_Aux_affine_conditional_structure
import Theorems.hex_4b.hex_26.Thm_UnaryParityLifting_Exact_Aux_star_halving
import Theorems.hex_6a.hex_c6.Thm_UnaryParityLifting_Exact_Aux_junta_representation
import Theorems.hex_53.hex_40.Thm_UnaryParityLifting_Exact_Aux_conical_combination
import Theorems.hex_9c.hex_f0.Thm_UnaryParityLifting_Exact_Aux_spectralNorm_combination_le
import Theorems.hex_4b.hex_f0.Thm_UnaryParityLifting_Exact_Aux_fourier_inversion_real

open UnaryParityLifting.Exact

noncomputable def ATC_h {m N : ℕ} (A : AffineSubspace (ZMod 2) ((Fin N × Fin m) → ZMod 2))
    (σ : Fin N → SamplerPair m) (z : Fin N → Bool) : ℝ :=
  ∑ X : Fin N × Fin m → Bool,
    (∏ i, completionProbability (selectPartial (σ i) (z i)) (fun j => X (i, j))) *
      affineIndicator A X

theorem ATC_sum_prod_one {m N : ℕ} (μ : PairLaw m) :
    ∑ σ : Fin N → SamplerPair m, (∏ i, (μ.probability (σ i) : ℝ)) = 1 := by
  have h1 : ∑ ω, (μ.probability ω : ℝ) = 1 := by
    rw [← NNReal.coe_sum, μ.total_one, NNReal.coe_one]
  rw [← Fintype.prod_sum (fun (_ : Fin N) ω => (μ.probability ω : ℝ))]
  simp [h1]

theorem ATC_errorBound {m : ℕ} (g : (Fin m → Bool) → Bool) (R : ℕ)
    (h0 : 0 ≤ gadgetDelta g) (h1 : gadgetDelta g ≤ 1) :
    errorBound g R = (1 - gadgetDelta g / 2) ^ R := by
  have hx : 0 < 1 - gadgetDelta g / 2 := by linarith
  unfold errorBound gadgetExponent
  rw [neg_neg, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
    Real.rpow_natCast]

theorem ATC_m_pos {m : ℕ} (g : (Fin m → Bool) → Bool) (hg : Function.Surjective g) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    obtain ⟨x, hx⟩ := hg true
    obtain ⟨y, hy⟩ := hg false
    have : x = y := Subsingleton.elim _ _
    rw [this, hy] at hx
    exact absurd hx (by decide)
  · exact h

theorem ATC_degree_mono {N : ℕ} (J : ConicalRepresentation (Fin N)) (a b : ℕ) (hab : a ≤ b)
    (h : J.DegreeLE a) : J.DegreeLE b := fun t ht => (h t ht).trans hab

theorem solution (m N R : ℕ) (g : (Fin m → Bool) → Bool)
    (hg : Function.Surjective g) (hstifling : LiftSAParity.IsOneStifling g)
    (hN : 1 ≤ N) (hR : 1 ≤ R)
    (A : AffineSubspace (ZMod 2) ((Fin N × Fin m) → ZMod 2)) :
    ∃ (J : ConicalRepresentation (Fin N)) (E : (Fin N → Bool) → ℝ),
      J.DegreeLE R ∧ J.mass ≤ (2 : ℝ) ^ R ∧
      (∀ z, average g (affineIndicator A) z = J.value z + E z) ∧
      (∀ z, 0 ≤ J.value z ∧ J.value z ≤ average g (affineIndicator A) z ∧
        average g (affineIndicator A) z ≤ 1) ∧
      FourierEntropyApprox.spectralNorm E ≤ errorBound g R ∧
      (∀ z, 0 ≤ E z ∧ E z ≤ errorBound g R) := by
  classical
  obtain ⟨μ, hcommon, hlaw, hstar⟩ := preimage_sampler m g hg hstifling
  obtain ⟨L, hL0, hLadd, hLσ⟩ := Aux.affine_conditional_structure (m := m) (N := N) A
  -- notation
  set P : (Fin N → SamplerPair m) → ℝ := fun σ => ∏ i, (μ.probability (σ i) : ℝ) with hPdef
  set T : (Fin N → SamplerPair m) → Finset (Fin N) := fun σ =>
    Finset.univ.filter (fun i => ∃ w ∈ L, (∀ i' j, (σ i').1 j = none → w (i', j) = 0) ∧
      ∃ j, w (i, j) ≠ 0) with hTdef
  set Ls : (Fin N → SamplerPair m) → Finset ((Fin N × Fin m) → ZMod 2) := fun σ =>
    L.filter (fun w => ∀ i j, (σ i).1 j = none → w (i, j) = 0) with hLsdef
  let common : (Fin N → SamplerPair m) → Prop := fun σ =>
    ∀ i j, (σ i).1 j = none ↔ (σ i).2 j = none
  let good : (Fin N → SamplerPair m) → Prop := fun σ => common σ ∧ (T σ).card ≤ R
  have hP0 : ∀ σ, 0 ≤ P σ := fun σ => Finset.prod_nonneg (fun i _ => (μ.probability (σ i)).2)
  have hPcommon : ∀ σ, P σ ≠ 0 → common σ := by
    intro σ hσ i j
    have : (μ.probability (σ i) : ℝ) ≠ 0 := by
      intro h0
      exact hσ (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    exact hcommon (σ i) (by exact_mod_cast this) j
  have hPsum : ∑ σ, P σ = 1 := ATC_sum_prod_one μ
  -- facts about h
  have hh0 : ∀ σ z, common σ → 0 ≤ ATC_h A σ z := fun σ z hc => ((hLσ σ hc).1 z).1
  have hh1 : ∀ σ z, common σ → ATC_h A σ z ≤ 1 := fun σ z hc => ((hLσ σ hc).1 z).2
  have hPh0 : ∀ σ z, 0 ≤ P σ * ATC_h A σ z := by
    intro σ z
    by_cases hσ : P σ = 0
    · simp [hσ]
    · exact mul_nonneg (hP0 σ) (hh0 σ z (hPcommon σ hσ))
  have hPh1 : ∀ σ z, P σ * ATC_h A σ z ≤ P σ := by
    intro σ z
    by_cases hσ : P σ = 0
    · simp [hσ]
    · exact mul_le_of_le_one_right (hP0 σ) (hh1 σ z (hPcommon σ hσ))
  have havg : ∀ z, average g (affineIndicator A) z = ∑ σ, P σ * ATC_h A σ z := by
    intro z
    exact Aux.average_eq_sampled g hg μ hlaw (affineIndicator A) z
  -- the juntas
  have hJex : ∀ σ, ∃ Jσ : ConicalRepresentation (Fin N), common σ →
      Jσ.DegreeLE (T σ).card ∧ (∀ x, Jσ.value x = ATC_h A σ x) ∧
      Jσ.mass * (2 : ℝ) ^ Fintype.card (Fin N) = (2 : ℝ) ^ (T σ).card * ∑ x, ATC_h A σ x := by
    intro σ
    by_cases hc : common σ
    · obtain ⟨Jσ, h1, h2, h3⟩ := Aux.junta_representation (T σ) (ATC_h A σ) (fun x => hh0 σ x hc)
        (by
          intro x y hxy
          apply ((hLσ σ hc).2.1 x y)
          intro i hi
          exact hxy i (by simpa [hTdef] using hi))
      exact ⟨Jσ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨⟨fun _ => 0⟩, fun h => absurd h hc⟩
  choose Jσ hJσ using hJex
  have hJmass : ∀ σ, good σ → (Jσ σ).mass ≤ (2 : ℝ) ^ R := by
    intro σ hgσ
    obtain ⟨_, _, h3⟩ := hJσ σ hgσ.1
    have hsum : ∑ x, ATC_h A σ x ≤ (2 : ℝ) ^ Fintype.card (Fin N) := by
      calc ∑ x, ATC_h A σ x ≤ ∑ _x : Fin N → Bool, (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => hh1 σ x hgσ.1)
        _ = (2 : ℝ) ^ Fintype.card (Fin N) := by simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card (Fin N) := by positivity
    have h2T : (2 : ℝ) ^ (T σ).card ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hgσ.2
    have : (Jσ σ).mass * (2 : ℝ) ^ Fintype.card (Fin N) ≤
        (2 : ℝ) ^ R * (2 : ℝ) ^ Fintype.card (Fin N) := by
      rw [h3]
      calc (2 : ℝ) ^ (T σ).card * ∑ x, ATC_h A σ x
          ≤ (2 : ℝ) ^ (T σ).card * (2 : ℝ) ^ Fintype.card (Fin N) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ (2 : ℝ) ^ R * (2 : ℝ) ^ Fintype.card (Fin N) :=
            mul_le_mul_of_nonneg_right h2T hpos.le
    exact le_of_mul_le_mul_right this hpos
  -- weights
  let c : (Fin N → SamplerPair m) → NNReal := fun σ =>
    if good σ then ∏ i, μ.probability (σ i) else 0
  have hc : ∀ σ, (c σ : ℝ) = if good σ then P σ else 0 := by
    intro σ
    by_cases hgσ : good σ
    · simp [c, hgσ, P]
    · simp [c, hgσ]
  obtain ⟨J, hJval, hJmass', hJdeg, -⟩ := Aux.conical_combination Finset.univ c Jσ
  let cE : (Fin N → SamplerPair m) → ℝ := fun σ => if good σ then 0 else P σ
  let E : (Fin N → Bool) → ℝ := fun z => ∑ σ, cE σ * ATC_h A σ z
  have hterm : ∀ σ z, P σ * ATC_h A σ z = (c σ : ℝ) * (Jσ σ).value z + cE σ * ATC_h A σ z := by
    intro σ z
    rw [hc σ]
    by_cases hgσ : good σ
    · simp only [hgσ, if_true, cE, (hJσ σ hgσ.1).2.1 z]
      ring
    · simp [hgσ, cE]
  have hdecomp : ∀ z, average g (affineIndicator A) z = J.value z + E z := by
    intro z
    rw [havg z, hJval z]
    simp only [E]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun σ _ => hterm σ z)
  have hE0 : ∀ z, 0 ≤ E z := by
    intro z
    apply Finset.sum_nonneg
    intro σ _
    by_cases hgσ : good σ
    · simp [cE, hgσ]
    · simpa [cE, hgσ] using hPh0 σ z
  have hJ0 : ∀ z, 0 ≤ J.value z := by
    intro z
    rw [hJval z]
    apply Finset.sum_nonneg
    intro σ _
    rw [hc σ]
    by_cases hgσ : good σ
    · simp only [hgσ, if_true, (hJσ σ hgσ.1).2.1 z]
      exact hPh0 σ z
    · simp [hgσ]
  have havg1 : ∀ z, average g (affineIndicator A) z ≤ 1 := by
    intro z
    rw [havg z, ← hPsum]
    exact Finset.sum_le_sum (fun σ _ => hPh1 σ z)
  -- delta facts
  have hm : 0 < m := ATC_m_pos g hg
  have hδ0 : 0 ≤ gadgetDelta g := by
    unfold gadgetDelta; positivity
  have hstar' : ∀ j, gadgetDelta g ≤
      ∑ ω : SamplerPair m, if j ∈ Finset.univ.filter (fun j => ω.1 j = none)
        then (μ.probability ω : ℝ) else 0 := by
    intro j
    have := (hstar j).2
    unfold starProbability at this
    simpa [selectPartial] using this
  have hδ1 : gadgetDelta g ≤ 1 := by
    refine (hstar' ⟨0, hm⟩).trans ?_
    rw [← NNReal.coe_one, ← μ.total_one, NNReal.coe_sum]
    apply Finset.sum_le_sum
    intro ω _
    split_ifs <;> simp
  have hEB := ATC_errorBound g R hδ0 hδ1
  -- spectral bound
  have hLpos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, hL0⟩
  have hν1 : ∑ ω, (μ.probability ω : ℝ) = 1 := by
    rw [← NNReal.coe_sum, μ.total_one, NNReal.coe_one]
  have key := Aux.star_halving N m (fun ω => (μ.probability ω : ℝ)) (fun ω => (μ.probability ω).2)
    hν1 (fun ω => Finset.univ.filter (fun j => ω.1 j = none)) (gadgetDelta g) hδ0 hδ1 hstar'
    L hL0 hLadd (R + 1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at key
  have key2 : ∑ σ, P σ * (if R + 1 ≤ (T σ).card then ((Ls σ).card : ℝ) else 0) ≤
      (1 - gadgetDelta g / 2) ^ (R + 1) * L.card := by
    convert key using 1
  have hterm2 : ∀ σ, |cE σ| * FourierEntropyApprox.spectralNorm (ATC_h A σ) ≤
      P σ * (if R + 1 ≤ (T σ).card then ((Ls σ).card : ℝ) else 0) / L.card := by
    intro σ
    have hrhs : 0 ≤ P σ * (if R + 1 ≤ (T σ).card then ((Ls σ).card : ℝ) else 0) / L.card := by
      apply div_nonneg _ hLpos.le
      apply mul_nonneg (hP0 σ)
      split_ifs <;> positivity
    by_cases hσ : P σ = 0
    · have : cE σ = 0 := by simp [cE, hσ]
      rw [this, abs_zero, zero_mul]
      exact hrhs
    have hcσ := hPcommon σ hσ
    by_cases hgσ : good σ
    · have : cE σ = 0 := by simp [cE, hgσ]
      rw [this, abs_zero, zero_mul]
      exact hrhs
    have hT : R + 1 ≤ (T σ).card := by
      by_contra hlt
      exact hgσ ⟨hcσ, by omega⟩
    have hce : cE σ = P σ := by simp [cE, hgσ]
    rw [hce, abs_of_nonneg (hP0 σ), if_pos hT, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (hP0 σ)
    rw [le_div_iff₀ hLpos]
    exact (hLσ σ hcσ).2.2
  have hspec : FourierEntropyApprox.spectralNorm E ≤ errorBound g R := by
    have h1 := Aux.spectralNorm_combination_le Finset.univ cE (ATC_h A)
    have hq0 : 0 ≤ 1 - gadgetDelta g / 2 := by linarith
    have hq1 : 1 - gadgetDelta g / 2 ≤ 1 := by linarith
    calc FourierEntropyApprox.spectralNorm E
        ≤ ∑ σ, |cE σ| * FourierEntropyApprox.spectralNorm (ATC_h A σ) := h1
      _ ≤ ∑ σ, P σ * (if R + 1 ≤ (T σ).card then ((Ls σ).card : ℝ) else 0) / L.card :=
          Finset.sum_le_sum (fun σ _ => hterm2 σ)
      _ = (∑ σ, P σ * (if R + 1 ≤ (T σ).card then ((Ls σ).card : ℝ) else 0)) / L.card := by
          rw [Finset.sum_div]
      _ ≤ ((1 - gadgetDelta g / 2) ^ (R + 1) * L.card) / L.card :=
          div_le_div_of_nonneg_right key2 hLpos.le
      _ = (1 - gadgetDelta g / 2) ^ (R + 1) := by field_simp
      _ ≤ (1 - gadgetDelta g / 2) ^ R := pow_le_pow_of_le_one hq0 hq1 (by omega)
      _ = errorBound g R := hEB.symm
  refine ⟨J, E, ?_, ?_, hdecomp, ?_, hspec, ?_⟩
  · apply hJdeg R
    intro σ _ hσ
    have hgσ : good σ := by
      by_contra hng
      exact hσ (by simp [c, hng])
    exact ATC_degree_mono _ _ _ hgσ.2 (hJσ σ hgσ.1).1
  · rw [hJmass']
    calc ∑ σ, (c σ : ℝ) * (Jσ σ).mass ≤ ∑ σ, P σ * (2 : ℝ) ^ R := by
          apply Finset.sum_le_sum
          intro σ _
          rw [hc σ]
          by_cases hgσ : good σ
          · simp only [hgσ, if_true]
            exact mul_le_mul_of_nonneg_left (hJmass σ hgσ) (hP0 σ)
          · simp only [hgσ, if_false, zero_mul]
            exact mul_nonneg (hP0 σ) (by positivity)
      _ = (2 : ℝ) ^ R := by rw [← Finset.sum_mul, hPsum, one_mul]
  · intro z
    refine ⟨hJ0 z, ?_, havg1 z⟩
    rw [hdecomp z]
    linarith [hE0 z]
  · intro z
    refine ⟨hE0 z, ?_⟩
    have := (Aux.fourier_inversion_real E z).2
    exact (le_abs_self _).trans (this.trans hspec)
