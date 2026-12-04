-- Prove2me | solution 1 for FullPriceTime.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T22:20:32.738691+00:00
-- url     : https://prove2.me/submissions/0cfd9765-ecdf-4054-86ed-bba8cf9bf563

import Mathlib
import Definitions.hex_e2.hex_64.Def_FullPriceTime_StandingAssumptions
import Definitions.hex_24.hex_bb.Def_FullPriceTime_linearCompensation
import Definitions.hex_7f.hex_dc.Def_FullPriceTime_IsFeasiblePair
import Definitions.hex_f9.hex_a7.Def_FullPriceTime_buyerUtility
import Definitions.hex_a4.hex_35.Def_FullPriceTime_IsFullPriceDecisionMaker
import Definitions.hex_96.hex_8f.Def_FullPriceTime_IsOptimalPlan
import Definitions.hex_7e.hex_92.Def_FullPriceTime_mrs

open Filter Topology

namespace FullPriceTime

/-- Raising `c_l` strictly raises `U` when `∂U/∂c_l ≠ 0` and `U` is monotone in `c_l`. -/
theorem lt_U_add_cl {U : ℝ × ℝ → ℝ} {tl cl s : ℝ}
    (hmono : MonotoneOn (fun c => U (tl, c)) (Set.Ici 0)) (hcl : 0 ≤ cl)
    (hd : DifferentiableAt ℝ U (tl, cl)) (hne : fderiv ℝ U (tl, cl) (0, 1) ≠ 0) (hs : 0 < s) :
    U (tl, cl) < U (tl, cl + s) := by
  by_contra h
  push_neg at h
  have hline : HasDerivAt (fun t : ℝ => (tl, cl + t)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).const_add cl)
  have hk : HasDerivAt (fun t : ℝ => U (tl, cl + t)) (fderiv ℝ U (tl, cl) (0, 1)) 0 := by
    have hf : HasFDerivAt U (fderiv ℝ U (tl, cl)) (tl, cl + 0) := by simpa using hd.hasFDerivAt
    have := hf.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  have hT := hk.tendsto_slope_zero_right
  have hev : (fun t : ℝ => t⁻¹ • (U (tl, cl + (0 + t)) - U (tl, cl + 0))) =ᶠ[𝓝[>] 0]
      fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT hs] with t ht
    have h1 : U (tl, cl) ≤ U (tl, cl + t) :=
      by simpa using hmono (Set.mem_Ici.2 hcl) (Set.mem_Ici.2 (by linarith [ht.1])) (by linarith [ht.1])
    have h2 : U (tl, cl + t) ≤ U (tl, cl + s) :=
      hmono (Set.mem_Ici.2 (by linarith [ht.1])) (Set.mem_Ici.2 (by linarith)) (by linarith [ht.2])
    simp only [zero_add, add_zero, smul_eq_mul]
    rw [show U (tl, cl + t) = U (tl, cl) by linarith, sub_self, mul_zero]
  exact hne (tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds)

/-- First-order conditions for an optimal plan of (PC) with linear compensation and an arbitrary
purchase decision `y` (only `0 ≤ r * y` is used). -/
theorem foc_core (T θ r δ y : ℝ) (U : ℝ × ℝ → ℝ) (O : ℝ → ℝ)
    (hUO : StandingAssumptions U O) (hθ : 0 < θ) (hry : 0 ≤ r * y) (p : Plan)
    (hp : IsOptimalPlan T U O (linearCompensation θ) r δ y p)
    (hdiff : DifferentiableAt ℝ U (p.tl, p.cl))
    (hUc : fderiv ℝ U (p.tl, p.cl) (0, 1) ≠ 0) :
    p.tl = T - p.tw - O p.cO - δ * y ∧
    p.cl = θ * p.tw - p.cO - r * y ∧
    (0 < p.tl → 0 < p.cl → mrs U (p.tl, p.cl) = θ) ∧
    (0 < p.cO → ∀ d : ℝ, HasDerivAt O d p.cO → d = -1 / θ) := by
  obtain ⟨⟨htl, hcl, htw, hcO, htime, hbud⟩, hopt⟩ := hp
  obtain ⟨-, -, hmono, -⟩ := hUO
  have hmon := hmono p.tl htl
  simp only [linearCompensation] at hbud
  have hstrict : ∀ s, 0 < s → U (p.tl, p.cl) < U (p.tl, p.cl + s) :=
    fun s hs => lt_U_add_cl hmon hcl hdiff hUc hs
  -- budget binds
  have hB : p.cl = θ * p.tw - p.cO - r * y := by
    by_contra hne
    have hs : 0 < θ * p.tw - p.cO - r * y - p.cl := by
      rcases lt_or_gt_of_ne hne with h | h <;> [linarith; linarith]
    have := hopt ⟨p.tl, p.cl + (θ * p.tw - p.cO - r * y - p.cl), p.tw, p.cO⟩
      ⟨htl, by linarith, htw, hcO, htime, by simp only [linearCompensation]; linarith⟩
    exact absurd this (not_le.2 (hstrict _ hs))
  -- time binds
  have hT : p.tl = T - p.tw - O p.cO - δ * y := by
    by_contra hne
    have hs : 0 < T - p.tw - O p.cO - δ * y - p.tl := by
      rcases lt_or_gt_of_ne hne with h | h <;> [linarith; linarith]
    set s := T - p.tw - O p.cO - δ * y - p.tl
    have := hopt ⟨p.tl, p.cl + θ * s, p.tw + s, p.cO⟩
      ⟨htl, by nlinarith, by linarith, hcO, by simp only; linarith,
        by simp only [linearCompensation]; nlinarith⟩
    exact absurd this (not_le.2 (hstrict _ (mul_pos hθ hs)))
  refine ⟨hT, hB, ?_, ?_⟩
  · intro htl0 hcl0
    have htw0 : 0 < p.tw := by
      by_contra h
      push_neg at h
      nlinarith
    -- move ε units of time from leisure to work
    set g : ℝ → ℝ := fun e => U (p.tl - e, p.cl + θ * e)
    have hline : HasDerivAt (fun e : ℝ => (p.tl - e, p.cl + θ * e)) ((-1 : ℝ), θ) 0 := by
      have h1 : HasDerivAt (fun e : ℝ => p.tl - e) (-1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_sub p.tl
      have h2 : HasDerivAt (fun e : ℝ => p.cl + θ * e) θ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul θ).const_add p.cl
      exact h1.prodMk h2
    have hg : HasDerivAt g (fderiv ℝ U (p.tl, p.cl) (-1, θ)) 0 := by
      have hf : HasFDerivAt U (fderiv ℝ U (p.tl, p.cl)) (p.tl - 0, p.cl + θ * 0) := by
        simpa using hdiff.hasFDerivAt
      have := hf.comp_hasDerivAt (0 : ℝ) hline
      simpa [g, Function.comp_def] using this
    have hmax : IsLocalMax g 0 := by
      have ev : ∀ f : ℝ → ℝ, Continuous f → 0 < f 0 → ∀ᶠ e in 𝓝 (0 : ℝ), 0 < f e :=
        fun f hf h0 => hf.continuousAt.eventually (lt_mem_nhds h0)
      filter_upwards [ev (fun e => p.tl - e) (by fun_prop) (by simpa using htl0),
        ev (fun e => p.cl + θ * e) (by fun_prop) (by simpa using hcl0),
        ev (fun e => p.tw + e) (by fun_prop) (by simpa using htw0)] with e he1 he2 he3
      have he : 0 < p.tl - e ∧ 0 < p.cl + θ * e ∧ 0 < p.tw + e := ⟨he1, he2, he3⟩
      have := hopt ⟨p.tl - e, p.cl + θ * e, p.tw + e, p.cO⟩
        ⟨he.1.le, he.2.1.le, he.2.2.le, hcO, by simp only; linarith,
          by simp only [linearCompensation]; nlinarith⟩
      simpa [g] using this
    have h0 := hmax.hasDerivAt_eq_zero hg
    have hsplit : ((-1 : ℝ), θ) = (-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + θ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    unfold mrs
    rw [div_eq_iff hUc]
    linarith
  · intro hcO0 d hd
    have htw0 : 0 < p.tw := by
      by_contra h
      push_neg at h
      nlinarith
    by_contra hne
    -- shift ε of expenditure into overhead, reinvest the time saved in work
    set h : ℝ → ℝ := fun e => -e + θ * (O p.cO - O (p.cO + e))
    have hh : HasDerivAt h (-1 - θ * d) 0 := by
      have hO : HasDerivAt (fun e : ℝ => O (p.cO + e)) d 0 := by
        have := (show HasDerivAt O d (0 + p.cO) by simpa using hd).comp_add_const 0 p.cO
        simpa [add_comm] using this
      have : HasDerivAt (fun e : ℝ => -e + θ * (O p.cO - O (p.cO + e))) (-1 + θ * (0 - d)) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).neg).add (((hasDerivAt_const _ _).sub hO).const_mul θ)
      convert this using 1
      ring
    have hne' : -1 - θ * d ≠ 0 := by
      intro h0
      apply hne
      field_simp
      linarith
    have hnmax : ¬ IsLocalMax h 0 := fun hm => hne' (hm.hasDerivAt_eq_zero hh)
    have hcont : ContinuousAt (fun e : ℝ => p.tw + (O p.cO - O (p.cO + e))) 0 := by
      have : ContinuousAt (fun e : ℝ => O (p.cO + e)) 0 := by
        exact hd.continuousAt.comp_of_eq
          (show Continuous fun e : ℝ => p.cO + e by fun_prop).continuousAt (by simp)
      exact continuousAt_const.add (continuousAt_const.sub this)
    have hev1 : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < p.tw + (O p.cO - O (p.cO + e)) :=
      hcont.eventually (lt_mem_nhds (by simpa using htw0))
    have hev2 : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < p.cO + e :=
      (show Continuous fun e : ℝ => p.cO + e by fun_prop).continuousAt.eventually
        (lt_mem_nhds (by simpa using hcO0))
    have hfreq : ∃ᶠ e in 𝓝 (0 : ℝ), h 0 < h e := by
      simpa [IsLocalMax, IsMaxFilter, Filter.not_eventually] using hnmax
    obtain ⟨e, he, h1, h2⟩ := (hfreq.and_eventually (hev1.and hev2)).exists
    have h00 : h 0 = 0 := by simp [h]
    rw [h00] at he
    have := hopt ⟨p.tl, p.cl + h e, p.tw + (O p.cO - O (p.cO + e)), p.cO + e⟩
      ⟨htl, by linarith, h1.le, h2.le, by simp only; linarith,
        by simp only [linearCompensation, h]; nlinarith⟩
    exact absurd this (not_le.2 (hstrict _ he))

/-- Shifting work time by `δ' - δ` maps plans feasible at `(r', δ')` to plans feasible at `(r, δ)`
when `r + θ δ = r' + θ δ'`. -/
theorem feasible_shift (T θ r δ r' δ' : ℝ) (O : ℝ → ℝ) (hθ : 0 < θ) (hr : 0 ≤ r)
    (hrd : r + θ * δ = r' + θ * δ') (q : Plan)
    (hq : IsFeasiblePlan T O (linearCompensation θ) r' δ' 1 q) :
    IsFeasiblePlan T O (linearCompensation θ) r δ 1 ⟨q.tl, q.cl, q.tw + (δ' - δ), q.cO⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
  simp only [linearCompensation, mul_one] at h5 h6
  refine ⟨h1, h2, ?_, h4, ?_, ?_⟩
  · by_contra hneg
    push_neg at hneg
    have : θ * (q.tw + (δ' - δ)) < 0 := mul_neg_of_pos_of_neg hθ hneg
    nlinarith
  · simp only [mul_one]; linarith
  · simp only [linearCompensation, mul_one]; nlinarith

theorem buyerUtility_eq (T θ r δ r' δ' : ℝ) (U : ℝ × ℝ → ℝ) (O : ℝ → ℝ) (hθ : 0 < θ)
    (hr : 0 ≤ r) (hr' : 0 ≤ r') (hrd : r + θ * δ = r' + θ * δ') :
    buyerUtility T U O (linearCompensation θ) r δ =
      buyerUtility T U O (linearCompensation θ) r' δ' := by
  unfold buyerUtility
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, feasible_shift T θ r' δ' r δ O hθ hr' hrd.symm q hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, feasible_shift T θ r δ r' δ' O hθ hr hrd q hq, rfl⟩

end FullPriceTime

theorem solution (T θ : ℝ) (U : ℝ × ℝ → ℝ) (O : ℝ → ℝ)
    (hUO : FullPriceTime.StandingAssumptions U O) (hθ : 0 < θ) :
    FullPriceTime.IsFullPriceDecisionMaker T U O (FullPriceTime.linearCompensation θ) ∧
    (∀ r δ r' δ' : ℝ, 0 ≤ r → 0 ≤ δ → 0 ≤ r' → 0 ≤ δ' →
      FullPriceTime.IsFeasiblePair T O (FullPriceTime.linearCompensation θ) r' δ' →
      r + θ * δ = r' + θ * δ' →
      FullPriceTime.buyerUtility T U O (FullPriceTime.linearCompensation θ) r δ =
        FullPriceTime.buyerUtility T U O (FullPriceTime.linearCompensation θ) r' δ') ∧
    (∀ y ∈ ({0, 1} : Set ℝ), ∀ r δ : ℝ, 0 ≤ r → 0 ≤ δ → ∀ p : FullPriceTime.Plan,
      FullPriceTime.IsOptimalPlan T U O (FullPriceTime.linearCompensation θ) r δ y p →
      0 < p.tl → 0 < p.cl →
      DifferentiableAt ℝ U (p.tl, p.cl) →
      fderiv ℝ U (p.tl, p.cl) (0, 1) ≠ 0 →
      FullPriceTime.mrs U (p.tl, p.cl) = θ) := by
  have h2 : ∀ r δ r' δ' : ℝ, 0 ≤ r → 0 ≤ δ → 0 ≤ r' → 0 ≤ δ' →
      FullPriceTime.IsFeasiblePair T O (FullPriceTime.linearCompensation θ) r' δ' →
      r + θ * δ = r' + θ * δ' →
      FullPriceTime.buyerUtility T U O (FullPriceTime.linearCompensation θ) r δ =
        FullPriceTime.buyerUtility T U O (FullPriceTime.linearCompensation θ) r' δ' :=
    fun r δ r' δ' hr _ hr' _ _ hrd =>
      FullPriceTime.buyerUtility_eq T θ r δ r' δ' U O hθ hr hr' hrd
  refine ⟨⟨θ, hθ, h2⟩, h2, ?_⟩
  intro y hy r δ hr _ p hp htl hcl hdiff hUc
  have hry : 0 ≤ r * y := by
    rcases hy with rfl | rfl <;> simp [hr]
  exact (FullPriceTime.foc_core T θ r δ y U O hUO hθ hry p hp hdiff hUc).2.2.1 htl hcl
