-- Prove2me | solution 1 for ShippingContracts.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:20:59.479102+00:00
-- url     : https://prove2.me/submissions/b15b0f26-a2fe-47bd-8e49-91529478a1f5

import Mathlib
import Definitions.hex_2a.hex_6d.Def_ShippingContracts_Model

open MeasureTheory ProbabilityTheory

namespace ShippingContracts.TheoremTwo

/-- The penalty term `E[p_o (r − S)⁺ + p_u (S − r)⁺]`. -/
noncomputable def pen (μ : Measure ℝ) (κ : Contract) (r q : ℝ) : ℝ :=
  ∫ x, (κ.po * max (r - min q x) 0 + κ.pu * max (min q x - r) 0) ∂μ

lemma seller_split (P : Params) (μ : Measure ℝ) (κ : Contract) (r q : ℝ) :
    sellerProfit P μ κ r q = sellerProfit P μ ⟨κ.nu, 0, 0⟩ r q - pen μ κ r q := by
  simp [sellerProfit, pen]

lemma flat_indep (P : Params) (μ : Measure ℝ) (ν r r' q : ℝ) :
    sellerProfit P μ ⟨ν, 0, 0⟩ r q = sellerProfit P μ ⟨ν, 0, 0⟩ r' q := by
  simp [sellerProfit]

lemma pen_nonneg (μ : Measure ℝ) (κ : Contract) (hpo : 0 ≤ κ.po) (hpu : 0 ≤ κ.pu) (r q : ℝ) :
    0 ≤ pen μ κ r q :=
  integral_nonneg fun _ => add_nonneg (mul_nonneg hpo (le_max_right _ _))
    (mul_nonneg hpu (le_max_right _ _))

/-- A reservation with zero penalty: `r = q` if `p_o = 0`, `r = 0` if `p_u = 0`. -/
lemma pen_zero (μ : Measure ℝ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) (κ : Contract)
    (hflat : κ.po = 0 ∨ κ.pu = 0) (q : ℝ) (hq : 0 ≤ q) :
    ∃ r : ℝ, 0 ≤ r ∧ pen μ κ r q = 0 := by
  rcases hflat with h | h
  · refine ⟨q, hq, ?_⟩
    unfold pen
    rw [h]
    have : ∀ x, (0 * max (q - min q x) 0 + κ.pu * max (min q x - q) 0) = 0 := fun x => by
      rw [show max (min q x - q) 0 = 0 from max_eq_right (by linarith [min_le_left q x])]; ring
    simp only [this, integral_zero]
  · refine ⟨0, le_rfl, ?_⟩
    unfold pen
    rw [h]
    have : (fun x => κ.po * max (0 - min q x) 0 + 0 * max (min q x - 0) 0) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hnn] with x hx
      rw [max_eq_right (by linarith [le_min hq hx])]; ring
    rw [integral_congr_ae this, integral_zero]

end ShippingContracts.TheoremTwo

open ShippingContracts ShippingContracts.TheoremTwo in
theorem solution (P : Params) (hPr : P.Prices)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hD : DemandLaw μ)
    (κ : Contract) (hκ : Feasible P κ) (hflat : κ.po = 0 ∨ κ.pu = 0) :
    (∀ r q : ℝ, SellerBR P μ κ r q → SellerBR P μ ⟨κ.nu, 0, 0⟩ r q) ∧
    (∀ r₀ q : ℝ, SellerBR P μ ⟨κ.nu, 0, 0⟩ r₀ q → ∃ r : ℝ, SellerBR P μ κ r q) ∧
    (∀ r q : ℝ, SellerBR P μ κ r q →
      (∀ cap : ℝ, shipperProfit P μ κ r q cap = shipperProfit P μ ⟨κ.nu, 0, 0⟩ r q cap) ∧
      sellerProfit P μ κ r q = sellerProfit P μ ⟨κ.nu, 0, 0⟩ r q) := by
  obtain ⟨-, hpu, -, hpo, -⟩ := hκ
  have hpn := pen_nonneg μ κ hpo hpu
  -- at a best response to `κ`, the flat profit at any `q' ≥ 0` is at most the `κ`-profit
  have key : ∀ r q, SellerBR P μ κ r q → ∀ r' q', 0 ≤ q' →
      sellerProfit P μ ⟨κ.nu, 0, 0⟩ r' q' ≤ sellerProfit P μ κ r q := by
    intro r q h r' q' hq'
    obtain ⟨r'', hr'', hz⟩ := pen_zero μ hD.nonneg κ hflat q' hq'
    have := h.2.2 r'' q' hr'' hq'
    rw [seller_split P μ κ r'' q', hz, flat_indep P μ κ.nu r'' r' q'] at this
    linarith
  have hzero : ∀ r q, SellerBR P μ κ r q → pen μ κ r q = 0 := by
    intro r q h
    have := key r q h r q h.2.1
    rw [seller_split P μ κ r q] at this
    linarith [hpn r q]
  refine ⟨fun r q h => ⟨h.1, h.2.1, fun r' q' _ hq' => ?_⟩, fun r₀ q h => ?_,
    fun r q h => ⟨fun cap => ?_, ?_⟩⟩
  · have := key r q h r' q' hq'
    rw [seller_split P μ κ r q, hzero r q h] at this
    linarith
  · obtain ⟨r, hr, hz⟩ := pen_zero μ hD.nonneg κ hflat q h.2.1
    refine ⟨r, hr, h.2.1, fun r' q' hr' hq' => ?_⟩
    have := h.2.2 r' q' hr' hq'
    rw [seller_split P μ κ r q, hz, seller_split P μ κ r' q',
      flat_indep P μ κ.nu r r₀ q]
    linarith [hpn r' q']
  · have := hzero r q h
    unfold pen at this
    simp only [shipperProfit, this]
    simp
  · rw [seller_split P μ κ r q, hzero r q h, sub_zero]
