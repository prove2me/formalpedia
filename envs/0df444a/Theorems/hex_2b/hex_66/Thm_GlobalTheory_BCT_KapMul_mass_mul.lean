-- Prove2me | Theorems.hex_2b.hex_66.Thm_GlobalTheory_BCT_KapMul_mass_mul
-- name    : GlobalTheory.BCT.KapMul.mass_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:19:03.078947+00:00
-- url     : https://prove2.me/theorems/2b662d7e-1271-51fa-b156-913c4b429c47
-- title:
--   Kap Mul: mass mul
-- statement:
--   The Kap Mul construction uses the mass mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L425-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaConstantMulOfCoprimeEllipticPolynomials.lean#L425-L492

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.KapMul.mass_mul {n a b : ℕ} (hn : a + b = n) (δ : GL (Fin n) E) (δ₁ : GL (Fin a) E) (δ₂ : GL (Fin b) E)
    (hc : IsCoprime (δ₁ * thE E a δ₁).val.charpoly (δ₂ * thE E b δ₂).val.charpoly)
    (hs : (δ * thE E n δ).val.charpoly.Separable)
    (h : (δ * thE E n δ).val.charpoly = (δ₁ * thE E a δ₁).val.charpoly * (δ₂ * thE E b δ₂).val.charpoly) :
    mass (thF E n) (ratF E n).range (ratF E n δ) =
      mass (thF E a) (ratF E a).range (ratF E a δ₁) * mass (thF E b) (ratF E b).range (ratF E b δ₂) := by sorry
