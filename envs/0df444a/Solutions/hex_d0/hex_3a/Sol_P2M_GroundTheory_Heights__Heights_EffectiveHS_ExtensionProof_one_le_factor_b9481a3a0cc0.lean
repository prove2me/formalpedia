-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_one_le_factor_b9481a3a0cc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:55:00.335587+00:00
-- url     : https://prove2.me/submissions/02da0f83-412f-44f3-baed-c42624bc26bf

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_cf.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_exp_div_ge_of_one_le_601fb7a316b4
import Theorems.hex_f0.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_le_curvEta_98e1b891ba9d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution {ε δ t : ℝ} (hε : 0 < ε) (hδε : δ ^ 2 ≤ ε ^ 2) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hpos : 0 < t + δ ^ 2) (hD : 1 ≤ D) :
    1 ≤ 2 * Real.exp 1 * (1 + ε ^ 2) ^ D * extFactor D ε δ t := by
  have ha : 0 < t + ε ^ 2 := by positivity
  have hb : 0 < 1 + ε ^ 2 := by positivity
  have hx : 1 ≤ extX ε t := by
    unfold extX
    have : Real.log (t + ε ^ 2) ≤ Real.log (1 + ε ^ 2) := Real.log_le_log ha (by linarith)
    linarith
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have key := exp_div_ge_of_one_le hx hDr
  have hden : 0 < extDen ε t := by
    unfold extDen
    have := le_curvEta hx
    nlinarith [sq_nonneg (extX ε t + 1)]
  have hexpx : Real.exp (extX ε t) = Real.exp 1 * (1 + ε ^ 2) / (t + ε ^ 2) := by
    unfold extX
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hb, Real.exp_log ha]
  have hexpDx : Real.exp (D * extX ε t) = Real.exp 1 ^ D * (1 + ε ^ 2) ^ D / (t + ε ^ 2) ^ D := by
    rw [Real.exp_nat_mul, hexpx, div_pow, mul_pow]
  have hexpD : Real.exp ((D : ℝ) - 1) * Real.exp 1 = Real.exp 1 ^ D := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    ring_nf
  have hmono : ((t + ε ^ 2) ^ D)⁻¹ ≤ ((t + δ ^ 2) ^ D)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le (by linarith) D)
  have hdef : extDen ε t = (extX ε t + 1) ^ 2 + curvEta (extX ε t) := rfl
  rw [← hdef, hexpDx] at key
  set P := (t + ε ^ 2) ^ D with hP
  set Q := (1 + ε ^ 2) ^ D with hQ
  set E1 := Real.exp 1 with hE1
  have hPpos : 0 < P := by positivity
  have hQpos : 0 < Q := by positivity
  have hE1pos : 0 < E1 := Real.exp_pos 1
  have hE1D : 0 < E1 ^ D := by positivity

  have k1 : Real.exp ((D : ℝ) - 1) * (P * extDen ε t) ≤ 2 * (E1 ^ D * Q) := by
    have := key
    rw [div_div, le_div_iff₀ (by positivity)] at this
    nlinarith
  have k3 : P * extDen ε t ≤ 2 * E1 * Q := by
    rw [← hexpD] at k1
    have h' : Real.exp ((D : ℝ) - 1) * (P * extDen ε t) ≤
        Real.exp ((D : ℝ) - 1) * (2 * E1 * Q) := by linarith [k1]
    exact le_of_mul_le_mul_left h' (Real.exp_pos _)
  have k4 : 1 ≤ 2 * E1 * Q * (P⁻¹ / extDen ε t) := by
    rw [show 2 * E1 * Q * (P⁻¹ / extDen ε t) = (2 * E1 * Q) / (P * extDen ε t) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold extFactor
  calc (1 : ℝ) ≤ 2 * E1 * Q * (P⁻¹ / extDen ε t) := k4
    _ ≤ 2 * E1 * Q * (((t + δ ^ 2) ^ D)⁻¹ / extDen ε t) := by gcongr
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
