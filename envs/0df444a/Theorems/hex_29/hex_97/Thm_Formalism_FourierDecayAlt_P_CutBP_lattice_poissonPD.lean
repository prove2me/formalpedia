-- Prove2me | Theorems.hex_29.hex_97.Thm_Formalism_FourierDecayAlt_P_CutBP_lattice_poissonPD
-- name    : Formalism.FourierDecayAlt.P.CutBP.lattice_poissonPD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:22:32.205582+00:00
-- url     : https://prove2.me/theorems/2997bd88-4756-5a54-80e2-b8e10fa6b9fe
-- title:
--   Cut BP: lattice poisson PD
-- statement:
--   The Cut BP construction uses the lattice poisson PD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGerm.lean#L83-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGerm.lean#L83-L179

import Definitions.hex_eb.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutBP
import Definitions.hex_3e.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGerm
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.lattice_poissonPD (E : ℂ → ℝ) (hE0 : ∀ z, 0 ≤ E z) (hEl : LowerSemicontinuous E) (hEi : Integrable E)
    (ω₁ ω₂ z₀ : ℂ) (hω : (conj ω₁ * ω₂).im ≠ 0) (A : ℂ → ℂ) (hA : PDDual ω₁ ω₂ A) :
    ENNReal.ofReal (|(conj ω₁ * ω₂).im| / Real.pi) *
        ∑' ab : ℤ × ℤ, ENNReal.ofReal (E (z₀ + (ab.1 : ℂ) * ω₁ + (ab.2 : ℂ) * ω₂)) ≤
      ∑' σ : {σ : ℂ // TBB.InDual ω₁ ω₂ σ},
        (‖(Real.pi⁻¹ : ℂ) * (∫ z : ℂ, P5.fsv σ.1 z * (E z : ℂ)) + A σ.1‖₊ : ℝ≥0∞) := by sorry
