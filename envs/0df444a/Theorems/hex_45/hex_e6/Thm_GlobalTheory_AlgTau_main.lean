-- Prove2me | Theorems.hex_45.hex_e6.Thm_GlobalTheory_AlgTau_main
-- name    : GlobalTheory.AlgTau.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:50:07.639711+00:00
-- url     : https://prove2.me/theorems/45e6e8e9-8474-522b-a106-d7e78b38ccf4
-- title:
--   Alg Tau: main
-- statement:
--   The Alg Tau construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsSideAlt.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsSideAlt.lean#L21-L36

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_58.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JTEqAndPowTwelveEqDD
import Definitions.hex_2e.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneityOfIsTauOfStatement
import Definitions.hex_a1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralJInvariantOfComplexMultiplicationStatement
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealLatticeHasNonrealMultiplierStatement
import Definitions.hex_b7.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicNormalizedWeierstrassValuesCmStatement
import Definitions.hex_cd.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinWeierstrassValuesLatticeTauStatement
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfLatticeTauLatticeMembershipStatement
import Definitions.hex_9f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideAlt
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_AlgebraicitySecondEisenstein_main
import Theorems.hex_ad.hex_63.Thm_GlobalTheory_JInt_main
import Theorems.hex_24.hex_ef.Thm_GlobalTheory_LatOfMult_main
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
open GlobalTheory GlobalTheory.AlgTau

theorem GlobalTheory.AlgTau.main : ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) (δ : K) (ι : K →+* ℂ) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (Λ : PeriodPair) (c Ω : ℂ) (τ : ℍ), 0 < d → δ ^ 2 = -(d : K) → GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.IsLatOf ι 𝔞 Λ → IsTauOf Λ c τ → Ω ^ 12 = latDisc Λ → (Ω * c / (2 * Real.pi * Complex.I)) ^ 12 = DD τ ∧ IsAlgebraic ℚ (jT τ) ∧ IsAlgebraic ℚ (G2s τ / (2 * (Real.pi : ℂ) * Complex.I) ^ 2 / (Ω * c / (2 * Real.pi * Complex.I)) ^ 2) ∧ ∀ (N : ℕ) [NeZero N] (x : Fin 2 → ZMod N), IsAlgebraic ℚ (wp N x τ / (Ω * c / (2 * Real.pi * Complex.I)) ^ 2) := by sorry
