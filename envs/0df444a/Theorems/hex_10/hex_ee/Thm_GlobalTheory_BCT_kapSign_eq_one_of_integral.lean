-- Prove2me | Theorems.hex_10.hex_ee.Thm_GlobalTheory_BCT_kapSign_eq_one_of_integral
-- name    : GlobalTheory.BCT.kapSign_eq_one_of_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T21:17:25.410462+00:00
-- url     : https://prove2.me/theorems/10ee89c8-8d6e-56c3-bdf1-d32065238dd3
-- title:
--   BCT: kap Sign eq one of integral
-- statement:
--   The BCT construction uses the kap Sign eq one of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalSignEqOneOfIntegralSeparableReductio.lean#L15-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLocalSignEqOneOfIntegralSeparableReductio.lean#L15-L85

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_d5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdIntegralMonicCoprimeDerivativeBezoutFactorStatement
import Definitions.hex_53.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAevalKernelsOrthogonalOfCoprimeStatement
import Definitions.hex_49.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalProjectionIntegralAdicStatement
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenOrdLConjGramDetOfUnitGramAdicCompletionStatement
import Definitions.hex_16.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLocalSignEqOneOfIntegralSeparableReductio
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT

theorem GlobalTheory.BCT.kapSign_eq_one_of_integral : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : Pl E),
    (∀ x, cj w (cj w x) = x) → (∀ x, Valued.v (cj w x) = Valued.v x) →
    ∀ P₀ : (w.adicCompletionIntegers E)[X], IsCoprime P₀ (derivative P₀) →
    ∀ γ : UL n w, γ.1.val.charpoly = P₀.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) →
    γ ∈ KL n w → ∀ Q₁ : (w.adicCompletion E)[X],
    Q₁ ∣ P₀.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) → kapSign n w Q₁ γ.1 = 1 := by sorry
