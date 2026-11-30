-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Cert.flow_certificate_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:32:00.554637+00:00
-- url     : https://prove2.me/submissions/1b1d4eb0-2f64-4b57-879a-c6320267b675

import Theorems.hex_26.hex_30.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_iff
import Theorems.hex_9a.hex_e3.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_integral

set_option autoImplicit false

open Finset FlowsNetworks.MaxFlow

theorem solution {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (hcapZ : ∀ p ∈ G.arcs, ∃ z : ℤ, G.cap p.1 p.2 = z) (b : N → ℕ) (P Q K : ℕ)
    (hQ : 0 < Q) (hK : 0 < K) :
    -- inequality (2) with L = P / Q and integer coefficient C_d t = K, for every set avoiding Src ...
    (∀ X : Finset N, Disjoint X Src →
      (P / Q : ℝ) * (X.sum fun v => (b v : ℝ)) ≤ K * arcSum G G.cap Xᶜ X) ↔
    -- ... iff with the common denominator Q K cleared, one integral flow from the sources
    -- delivers P b(v) to every remaining vertex v
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ (Q * K : ℕ) * G.cap p.1 p.2) ∧
      (∀ v, v ∉ Src → -netFlowOut G g v = P * b v) ∧
      ∀ p ∈ G.arcs, ∃ z : ℤ, g p.1 p.2 = z := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hQKR : (0 : ℝ) < ((Q * K : ℕ) : ℝ) := by push_cast; positivity
  let G' : Network N :=
    { arcs := G.arcs, loopless := G.loopless, cap := fun u v => ((Q * K : ℕ) : ℝ) * G.cap u v,
      cap_nonneg := fun p hp => mul_nonneg hQKR.le (G.cap_nonneg p hp) }
  have hnet : ∀ g v, netFlowOut G' g v = netFlowOut G g v := fun _ _ => rfl
  have harc : ∀ X : Finset N, arcSum G' G'.cap Xᶜ X = ((Q * K : ℕ) : ℝ) * arcSum G G.cap Xᶜ X := by
    intro X
    simp only [arcSum, arcsBetween, mul_sum]
    rfl
  have hw : ∀ v, (0 : ℝ) ≤ P * b v := fun v => by positivity
  have hsum : ∀ X : Finset N, (X.sum fun v => (P : ℝ) * b v) = P * X.sum fun v => (b v : ℝ) :=
    fun X => (mul_sum _ _ _).symm
  have hcond : (∀ X : Finset N, Disjoint X Src →
      (P / Q : ℝ) * (X.sum fun v => (b v : ℝ)) ≤ K * arcSum G G.cap Xᶜ X) ↔
      ∀ X : Finset N, Disjoint X Src → (X.sum fun v => (P : ℝ) * b v) ≤ arcSum G' G'.cap Xᶜ X := by
    constructor
    · intro h X hX
      have := h X hX
      rw [hsum, harc]
      rw [div_mul_eq_mul_div, div_le_iff₀ hQR] at this
      push_cast
      linarith
    · intro h X hX
      have := h X hX
      rw [hsum, harc] at this
      push_cast at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hQR]
      linarith
  constructor
  · intro hc
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ :=
      ChenCapacityTerminals.Exact.Cert.demand_feasibility_integral G' Src (fun v => (P : ℝ) * b v) hw
        (hcond.mp hc)
        (fun p hp => by
          obtain ⟨z, hz⟩ := hcapZ p hp
          exact ⟨(Q * K : ℕ) * z, by simp only [G', hz]; push_cast; ring⟩)
        (fun v => ⟨P * b v, by push_cast; ring⟩)
    exact ⟨g, hg1, hg2, fun v hv => by rw [← hnet]; exact hg3 v hv, hg4⟩
  · rintro ⟨g, hg1, hg2, hg3, -⟩
    apply hcond.mpr
    exact (ChenCapacityTerminals.Exact.Cert.demand_feasibility_iff G' Src (fun v => (P : ℝ) * b v) hw).mpr
      ⟨g, hg1, hg2, fun v hv => by rw [hnet]; exact hg3 v hv⟩
