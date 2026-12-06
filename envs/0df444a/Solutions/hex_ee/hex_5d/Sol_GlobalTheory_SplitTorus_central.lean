-- Prove2me | solution 1 for GlobalTheory.SplitTorus.central
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:57:22.379343+00:00
-- url     : https://prove2.me/submissions/7be6b07f-d455-4e36-925e-a2d3007e8303

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_cd.hex_6e.Thm_GlobalTheory_SplitTorus_act
import Theorems.hex_ca.hex_8e.Thm_GlobalTheory_SplitTorus_bJ_pq
import Theorems.hex_09.hex_c3.Thm_GlobalTheory_SplitTorus_bJ_qp
import Theorems.hex_4e.hex_9f.Thm_GlobalTheory_SplitTorus_bJ_smul_left
import Theorems.hex_55.hex_e0.Thm_GlobalTheory_SplitTorus_bJ_smul_right
import Theorems.hex_49.hex_98.Thm_GlobalTheory_SplitTorus_bJ_transfer
import Theorems.hex_2e.hex_b4.Thm_GlobalTheory_SplitTorus_col_ne_zero
import Theorems.hex_b2.hex_cb.Thm_GlobalTheory_SplitTorus_first_flag_space_one_dimensional
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SplitTorus_jm_jm_mulVec
import Theorems.hex_cc.hex_6f.Thm_GlobalTheory_SplitTorus_jm_swap
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_SplitTorus_mat_ext
import Theorems.hex_e3.hex_7a.Thm_P2M_GlobalTheory_SplitTorus_uMat_mul__6db34dd5845d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}
variable {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
include hP hpq hG
theorem solution {a : ℕ} {j : Fin a → ℕ} {W : Flag n a} (h : 0 < a) (hW : IsIsoFlag ε j W)
    (hj : j ⟨0, h⟩ = 1) (he : P *ᵥ Pi.single p 1 ∈ W ⟨1, Nat.succ_lt_succ h⟩) {c : ℂ}
    (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d : Fin n → ℂ) (l : ℂ) (hdp : d p = l) (hdq : d q = l) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1)
    (g : Formalism.REAL.UJ ε) (hg : uMat g = P * diagonal d * P⁻¹) (m : Formalism.REAL.UJ ε) (hm : m ∈ leviOne ε W) :
    g * m = m * g := by
  have hmF : m ∈ flagM ε W := hm.1
  have hkF : m⁻¹ ∈ flagM ε W := ((leviOne ε W).inv_mem hm).1
  have hMK : uMat m * uMat m⁻¹ = 1 := by rw [← uMat_mul', mul_inv_cancel]; rfl
  have hKM : uMat m⁻¹ * uMat m = 1 := by rw [← uMat_mul', inv_mul_cancel]; rfl
  have hMJ : (uMat m)ᴴ * Jm ε * uMat m = Jm ε := m.2
  have hKJ : (uMat m⁻¹)ᴴ * Jm ε * uMat m⁻¹ = Jm ε := (m⁻¹).2
  have hJM := jm_swap hKJ hKM
  have hJK := jm_swap hMJ hMK
  have he0 := col_ne_zero hP p
  obtain ⟨μ, hμ⟩ := first_flag_space_one_dimensional hW h hj he he0 (hmF _ _ he).1
  obtain ⟨ν, hν⟩ := first_flag_space_one_dimensional hW h hj he he0 (hmF _ _ he).2
  obtain ⟨κ, hκ⟩ := first_flag_space_one_dimensional hW h hj he he0 (hkF _ _ he).1
  obtain ⟨ρ, hρ⟩ := first_flag_space_one_dimensional hW h hj he he0 (hkF _ _ he).2
  have hKe' : uMat m⁻¹ *ᵥ (P *ᵥ Pi.single q 1) = ν • (P *ᵥ Pi.single q 1) := by
    have e1 : uMat m⁻¹ *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) =
        Jm ε *ᵥ ((Jm ε * uMat m⁻¹) *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1))) := by
      rw [← mulVec_mulVec, jm_jm_mulVec]
    rw [hc, mulVec_smul, e1, hJK, ← mulVec_mulVec, jm_jm_mulVec, hν, mulVec_smul, smul_comm]
  have hMe' : uMat m *ᵥ (P *ᵥ Pi.single q 1) = ρ • (P *ᵥ Pi.single q 1) := by
    have e1 : uMat m *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1)) =
        Jm ε *ᵥ ((Jm ε * uMat m) *ᵥ (Jm ε *ᵥ (P *ᵥ Pi.single p 1))) := by
      rw [← mulVec_mulVec, jm_jm_mulVec]
    rw [hc, mulVec_smul, e1, hJM, ← mulVec_mulVec, jm_jm_mulVec, hρ, mulVec_smul, smul_comm]
  have hμν : μ = star ν := by
    have h1 := bJ_transfer hJM (P *ᵥ Pi.single q 1) (P *ᵥ Pi.single p 1)
    rw [hμ, hKe', bJ_smul_right, bJ_smul_left, bJ_qp hP hpq hG] at h1
    simpa using h1
  have hρκ : ρ = star κ := by
    have h1 := bJ_transfer hJM (P *ᵥ Pi.single p 1) (P *ᵥ Pi.single q 1)
    rw [hMe', hκ, bJ_smul_right, bJ_smul_left, bJ_pq hP hpq hG] at h1
    simpa using h1
  refine Subtype.ext (Units.ext ?_)
  show uMat g * uMat m = uMat m * uMat g
  refine mat_ext fun y => ?_
  have e1 : (uMat g * uMat m) *ᵥ y = uMat g *ᵥ (uMat m *ᵥ y) := by rw [mulVec_mulVec]
  have e2 : (uMat m * uMat g) *ᵥ y = uMat m *ᵥ (uMat g *ᵥ y) := by rw [mulVec_mulVec]
  rw [e1, e2, hg, act hP hpq hG d hd, act hP hpq hG d hd, hdp, hdq, bJ_transfer hJM, bJ_transfer hJM,
    hKe', hκ, bJ_smul_left, bJ_smul_left]
  simp only [mulVec_add, mulVec_smul, hμ, hMe', hμν, hρκ]
  module
