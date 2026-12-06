-- Prove2me | solution 2 for GlobalTheory.SplitTorus.keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:29:16.179771+00:00
-- url     : https://prove2.me/submissions/1a2cf718-bb9a-4b15-af2f-66b031c7764b

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
import Theorems.hex_23.hex_14.Thm_GlobalTheory_SplitTorus_jm_jm_mulVec
import Theorems.hex_cd.hex_6e.Thm_GlobalTheory_SplitTorus_act
import Theorems.hex_61.hex_de.Thm_GlobalTheory_SplitTorus_conjT_eq
import Theorems.hex_09.hex_98.Thm_GlobalTheory_SplitTorus_bJ_twist
import Theorems.hex_19.hex_bf.Thm_GlobalTheory_SplitTorus_conj_mul_conj
import Theorems.hex_6f.hex_27.Thm_Formalism_HC_HostRaw_conj_mul_conj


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
namespace GlobalTheory.SplitTorus
theorem _root_.solution {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) {p q : Fin n} (hpq : p ≠ q)
    (hG : ∀ a b, (a = p ∨ a = q ∨ b = p ∨ b = q) →
      (Pᴴ * Jm ε * P) a b = if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0)
    {c : ℂ} (hc : P *ᵥ Pi.single q 1 = c • (Jm ε *ᵥ (P *ᵥ Pi.single p 1)))
    (d d' : Fin n → ℂ) (hd : ∀ a, a ≠ p → a ≠ q → d a = 1) (hd' : ∀ a, a ≠ p → a ≠ q → d' a = 1)
    (hdd : ∀ a, d a * d' a = 1) (M : Matrix (Fin n) (Fin n) ℂ) (hMd : M = P * diagonal d * P⁻¹)
    (hM : Mᴴ * Jm ε * M = Jm ε) (y : Fin n → ℂ) (hy : bJ ε (P *ᵥ Pi.single p 1) y = 0) :
    (∃ s : ℂ, M *ᵥ y = y + s • (P *ᵥ Pi.single p 1)) ∧
      ∃ s : ℂ, Mᴴ *ᵥ y = y + s • (P *ᵥ Pi.single p 1) := by
  constructor
  · exact ⟨_, by rw [hMd, act hP hpq hG d hd y, hy, mul_zero, zero_smul, add_zero]⟩
  · have hMN : M * (P * diagonal d' * P⁻¹) = 1 := hMd ▸ conj_mul_conj hP d d' hdd
    refine ⟨((d' q - 1) * bJ ε (P *ᵥ Pi.single p 1) (Jm ε *ᵥ y)) * c, ?_⟩
    rw [conjT_eq hM hMN, ← mulVec_mulVec, ← mulVec_mulVec, act hP hpq hG d' hd' (Jm ε *ᵥ y), hc,
      bJ_twist, hy, mul_zero, mul_zero, zero_smul, add_zero, mulVec_add, mulVec_smul, mulVec_smul,
      jm_jm_mulVec, jm_jm_mulVec, smul_smul]
end GlobalTheory.SplitTorus
