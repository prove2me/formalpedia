-- Prove2me | Theorems.hex_47.hex_87.Thm_GlobalTheory_CMSize_main
-- name    : GlobalTheory.CMSize.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:52:48.555541+00:00
-- url     : https://prove2.me/theorems/4787d861-801e-5b67-b338-e53a3d2dfa4c
-- title:
--   CMSize: main
-- statement:
--   The CMSize construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenominatorBoundWeierstrassCmTorsion.lean#L30-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenominatorBoundWeierstrassCmTorsion.lean#L30-L96

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_f7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundMultiplierSqrtNegDStatement
import Definitions.hex_22.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationBoundAtRamifiedPrimeStatement
import Definitions.hex_39.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationBoundThreeInertStatement
import Definitions.hex_f3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyFormulaWeierstrassPIntegralStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastBasicPropertiesStatement
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassPTorsionNonrealMultiplierStatement
import Definitions.hex_27.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenominatorBoundWeierstrassCmTorsion
import Theorems.hex_5b.hex_96.Thm_GlobalTheory_ArithThreeInert_main
import Theorems.hex_5d.hex_e1.Thm_GlobalTheory_IsogFormula_main
import Theorems.hex_ad.hex_63.Thm_GlobalTheory_JInt_main
import Theorems.hex_36.hex_69.Thm_GlobalTheory_SzMult_main
import Theorems.hex_1b.hex_e9.Thm_GlobalTheory_SzRamified_main
import Theorems.hex_9c.hex_19.Thm_GlobalTheory_SzRules_main
import Theorems.hex_f6.hex_d5.Thm_GlobalTheory_TauSmul_main
import Theorems.hex_9c.hex_0a.Thm_GlobalTheory_WpFam_AddCharZMod_main
import Theorems.hex_95.hex_60.Thm_GlobalTheory_WpFam_DerivExpansion_main
import Theorems.hex_a8.hex_cc.Thm_GlobalTheory_WpFam_ExpP_main
import Theorems.hex_b0.hex_fa.Thm_GlobalTheory_WpFam_ExpansionB_main
import Theorems.hex_7f.hex_c1.Thm_GlobalTheory_WpFam_LatConst_main
import Theorems.hex_cc.hex_8e.Thm_GlobalTheory_WpFam_LatTorsVal_main
import Theorems.hex_c0.hex_8b.Thm_GlobalTheory_WpFam_RowsSummed_main
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_WpFam_TauVal_main
import Theorems.hex_4a.hex_87.Thm_GlobalTheory_WpFam_TorsMem_main
import Theorems.hex_2c.hex_1c.Thm_GlobalTheory_WpInt_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.CMSize

theorem GlobalTheory.CMSize.main : ∀ (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (d : ℕ) (L : PeriodPair) (Ω P : ℂ) (M : ℕ), d.Prime → 4 < d → MulStable L (Complex.I * (Real.sqrt d : ℝ)) → Ω ^ 12 = latDisc L → ¬ l ∣ M → P ∉ L.lattice → (M : ℂ) * P ∈ L.lattice → Sz l lam (if l = 2 then (if d % 4 = 3 then 1 else 2) else if l = d then 1 / 2 else 0) ((s2 L + L.weierstrassP P) / Ω ^ 2) := by sorry
