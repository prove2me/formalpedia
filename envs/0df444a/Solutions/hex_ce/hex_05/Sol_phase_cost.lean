-- Prove2me | solution 1 for phase_cost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:55.618119+00:00
-- url     : https://prove2.me/submissions/0bd337f3-a227-442f-8f44-e08f0f10de22

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b5.hex_ff.Thm_kyFan_le_posTrace
public import Theorems.hex_2d.hex_11.Thm_IsAdmissiblePath_lintegral_posTrace_lt_top
public import Theorems.hex_c7.hex_ce.Thm_phase_cost_finset

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 2 * Real.pi) :
    crossingCount U α (Ioo 0 b) < ⊤ ∧
      ∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ crossingCount U α (Ioo 0 b) →
        ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (generator U b t) := by
  have hclaim : ∀ m : ℕ, 1 ≤ m → (m : ℕ∞) ≤ crossingCount U α (Ioo 0 b) →
      ENNReal.ofReal (α * m) ≤ ∫⁻ t in Icc 0 b, kyFan m (generator U b t) := by
    intro m hm1 hm
    have hlt : ((m - 1 : ℕ) : ℕ∞) < crossingCount U α (Ioo 0 b) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hm1 one_pos) hm
    unfold crossingCount at hlt
    obtain ⟨s, hs⟩ := lt_iSup_iff.1 hlt
    obtain ⟨hsI, hs'⟩ := lt_iSup_iff.1 hs
    refine phase_cost_finset hU hα0 hα s hsI m ?_
    have h1 := Order.add_one_le_of_lt hs'
    have e : ((m - 1 : ℕ) : ℕ∞) + 1 = m := by
      rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel hm1]
    rwa [e] at h1
  refine ⟨?_, hclaim⟩
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hB := hU.lintegral_posTrace_lt_top
  obtain ⟨m, hm⟩ := exists_nat_gt ((∫⁻ t in Icc 0 b, posTrace (generator U b t)).toReal / α)
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg ENNReal.toReal_nonneg hα0.le) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have h1 := hclaim m hm1 (by rw [htop]; exact le_top)
  have h2 : ∫⁻ t in Icc 0 b, kyFan m (generator U b t) ≤
      ∫⁻ t in Icc 0 b, posTrace (generator U b t) :=
    lintegral_mono fun t => kyFan_le_posTrace m _
  have h3 : ∫⁻ t in Icc 0 b, posTrace (generator U b t) < ENNReal.ofReal (α * m) := by
    rw [← ENNReal.ofReal_toReal hB.ne]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [div_lt_iff₀ hα0] at hm
    linarith
  exact absurd (h1.trans h2) (not_le.2 h3)
