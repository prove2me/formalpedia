-- Prove2me | solution 1 for PoWMining.CapacityStatics.share_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:18:28.589151+00:00
-- url     : https://prove2.me/submissions/c06869e5-21fa-4a41-8b0b-e1eece2791f1

import Mathlib
import Definitions.hex_32.hex_61.Def_PoWMining_CapacityStatics_ClosedForms

set_option autoImplicit false
open Filter Topology
open PoWMining.CostStatics (cumCost gH fH hstar share)

lemma C_pos {n : ℕ} (c : Fin n → ℝ) (hn : 2 ≤ n) (hc : ∀ k, 0 < c k) : 0 < cumCost c := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Finset.sum_pos (fun k _ => hc k) Finset.univ_nonempty

lemma m_pos {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma gH_eq {n : ℕ} (c : Fin n → ℝ) (γ R : ℝ) (hγ : 0 < γ) :
    gH c γ R = (Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) - cumCost c) / (2 * γ) := by
  unfold gH; rw [if_pos hγ]

lemma g_alg (C S m R γ : ℝ) (hγ : 0 < γ) (hS2 : S ^ 2 = C ^ 2 + 4 * m * R * γ) (hSC : C < S) :
    0 < (S - C) / (2 * γ) ∧ C + 2 * γ * ((S - C) / (2 * γ)) = S ∧
    γ * ((S - C) / (2 * γ)) ^ 2 + C * ((S - C) / (2 * γ)) = m * R := by
  refine ⟨div_pos (by linarith) (by positivity), ?_, ?_⟩
  · field_simp; ring
  · field_simp
    nlinarith [hS2]

lemma gH_facts {n : ℕ} (c : Fin n → ℝ) (hn : 2 ≤ n) (hc : ∀ k, 0 < c k) (γ R : ℝ)
    (hγ : 0 < γ) (hR : 0 < R) :
    0 < gH c γ R ∧ cumCost c + 2 * γ * gH c γ R = Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) ∧
    γ * gH c γ R ^ 2 + cumCost c * gH c γ R = ((n : ℝ) - 1) * R := by
  have hC := C_pos c hn hc
  have hm := m_pos hn
  have hpos : 0 < 4 * ((n : ℝ) - 1) * R * γ := by positivity
  have hS2 : Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) ^ 2
      = cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ := Real.sq_sqrt (by positivity)
  have hSC : cumCost c < Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) :=
    (Real.lt_sqrt hC.le).2 (by linarith)
  rw [gH_eq c γ R hγ]
  exact g_alg _ _ _ _ _ hγ hS2 hSC

lemma hasDerivAt_g_gamma {n : ℕ} (c : Fin n → ℝ) (hn : 2 ≤ n) (hc : ∀ k, 0 < c k) (γ R : ℝ)
    (hγ : 0 < γ) (hR : 0 < R) :
    HasDerivAt (fun x => gH c x R)
      (-(gH c γ R ^ 2 / (cumCost c + 2 * γ * gH c γ R))) γ := by
  obtain ⟨hg, hgS, hq⟩ := gH_facts c hn hc γ R hγ hR
  have hC := C_pos c hn hc
  have hm := m_pos hn
  have hev : (fun x => gH c x R) =ᶠ[𝓝 γ] fun x =>
      (Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * x) - cumCost c) / (2 * x) := by
    filter_upwards [eventually_gt_nhds hγ] with x hx
    exact gH_eq c x R hx
  have h1 : HasDerivAt (fun x : ℝ => cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * x)
      (4 * ((n : ℝ) - 1) * R) γ := by
    simpa using ((hasDerivAt_id γ).const_mul (4 * ((n : ℝ) - 1) * R)).const_add (cumCost c ^ 2)
  have hne : cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ ≠ 0 := by positivity
  have h2 := h1.sqrt hne
  have h3 := (h2.sub_const (cumCost c)).div ((hasDerivAt_id γ).const_mul 2) (by simp; positivity)
  refine (h3.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hgS, gH_eq c γ R hγ]
  have hS2 : Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) ^ 2
      = cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ := Real.sq_sqrt (by positivity)
  have hSpos : 0 < Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) := by positivity
  set C := cumCost c
  set S := Real.sqrt (C ^ 2 + 4 * ((n : ℝ) - 1) * R * γ)
  have key : 4 * ((n : ℝ) - 1) * R = (S ^ 2 - C ^ 2) / γ := by
    rw [eq_div_iff hγ.ne']; linarith
  simp only [id]
  rw [key]
  field_simp
  ring

lemma hasDerivAt_g_R {n : ℕ} (c : Fin n → ℝ) (hn : 2 ≤ n) (hc : ∀ k, 0 < c k) (γ R : ℝ)
    (hγ : 0 < γ) (hR : 0 < R) :
    HasDerivAt (fun x => gH c γ x)
      (((n : ℝ) - 1) / (cumCost c + 2 * γ * gH c γ R)) R := by
  obtain ⟨hg, hgS, hq⟩ := gH_facts c hn hc γ R hγ hR
  have hC := C_pos c hn hc
  have hm := m_pos hn
  have hfun : (fun x => gH c γ x) = fun x =>
      (Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * x * γ) - cumCost c) / (2 * γ) := by
    funext x; exact gH_eq c γ x hγ
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * x * γ)
      (4 * ((n : ℝ) - 1) * γ) R := by
    simpa using (((hasDerivAt_id R).const_mul (4 * ((n : ℝ) - 1))).mul_const γ).const_add (cumCost c ^ 2)
  have hne : cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ ≠ 0 := by positivity
  have h2 := h1.sqrt hne
  have h3 := (h2.sub_const (cumCost c)).div_const (2 * γ)
  refine h3.congr_deriv ?_
  rw [hgS]
  have hSpos : 0 < Real.sqrt (cumCost c ^ 2 + 4 * ((n : ℝ) - 1) * R * γ) := by positivity
  field_simp
  ring

-- Aggregate lemmas above are reproduced from vebis's public accepted proof,
-- submission 3b8e5b23-2860-4cde-8c6b-ba86cb1cd2b9 (Apache-2.0).
open PoWMining.CapacityStatics (Standing)

theorem solution {n : ℕ} (c : Fin n → ℝ) (γ R : ℝ) (hS : Standing c γ R) (i : Fin n) :
    let C := PoWMining.CostStatics.cumCost c
    let g := PoWMining.CostStatics.gH c γ R
    let f := PoWMining.CostStatics.hstar c γ R i
    HasDerivAt (fun x => PoWMining.CostStatics.share c x R i)
        (-(1 / (R + γ * g ^ 2)) * (f * g - g ^ 2 / (C + 2 * γ * g) * (c i + 2 * γ * f))) γ ∧
      -(1 / (R + γ * g ^ 2)) * (f * g - g ^ 2 / (C + 2 * γ * g) * (c i + 2 * γ * f)) =
        -(1 / (R + γ * g ^ 2)) *
          (f * (g - γ * g ^ 2 / (C + 2 * γ * g)) - g ^ 2 / (C + 2 * γ * g) * (c i + γ * f)) ∧
    HasDerivAt (fun x => PoWMining.CostStatics.share c γ x i)
        (1 / (R + γ * g ^ 2) *
          (g / R * (c i + γ * f) - ((n : ℝ) - 1) * ((c i + 2 * γ * f) / (C + 2 * γ * g)))) R ∧
      1 / (R + γ * g ^ 2) *
          (g / R * (c i + γ * f) - ((n : ℝ) - 1) * ((c i + 2 * γ * f) / (C + 2 * γ * g))) =
        1 / (R + γ * g ^ 2) *
          ((c i + γ * f) * (g / R - ((n : ℝ) - 1) / (C + 2 * γ * g)) -
            ((n : ℝ) - 1) * (γ * f / (C + 2 * γ * g))) := by

  intro C g f
  have hγ := hS.γ_pos
  have hR := hS.R_pos
  have hC : 0 < C := C_pos c hS.two_le hS.c_pos
  have hg : 0 < g := (gH_facts c hS.two_le hS.c_pos γ R hγ hR).1
  have hD : R + γ * g ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hE : C + 2 * γ * g ≠ 0 := ne_of_gt (by positivity)
  have hdg : HasDerivAt (fun x => gH c x R) (-(g ^ 2 / (C + 2 * γ * g))) γ :=
    hasDerivAt_g_gamma c hS.two_le hS.c_pos γ R hγ hR
  have hdR : HasDerivAt (fun x => gH c γ x) (((n : ℝ) - 1) / (C + 2 * γ * g)) R :=
    hasDerivAt_g_R c hS.two_le hS.c_pos γ R hγ hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hnum := hdg.mul ((hdg.const_mul (c i)).const_sub R)
    have hden := ((hasDerivAt_id γ).mul (hdg.pow 2)).const_add R
    have hs := (hnum.div hden hD).div hdg hg.ne'
    refine hs.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
    dsimp only [C, g, f, hstar, fH]
    dsimp only [C, g] at hg hD hE
    field_simp [hg.ne', hD, hE, hR.ne'] <;> ring
  · ring
  · have hnum := hdR.mul ((hasDerivAt_id R).sub (hdR.const_mul (c i)))
    have hden := (hasDerivAt_id R).add ((hdR.pow 2).const_mul γ)
    have hs := (hnum.div hden hD).div hdR hg.ne'
    refine hs.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id]
    dsimp only [C, g, f, hstar, fH]
    dsimp only [C, g] at hg hD hE
    field_simp [hg.ne', hD, hE, hR.ne'] <;> ring
  · ring
