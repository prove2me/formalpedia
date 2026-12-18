-- Prove2me | Theorems.hex_2f.hex_df.Thm_GlobalTheory_Dieu_ColengthDegree_one_le_deg
-- name    : GlobalTheory.Dieu.ColengthDegree.one_le_deg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:36:49.714103+00:00
-- url     : https://prove2.me/theorems/2fdf530d-0eb6-5097-a494-6a306e9c2d53
-- title:
--   Colength Degree: one le deg
-- statement:
--   The Colength Degree construction uses the one le deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelDegreeLeDieudonneColength.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelDegreeLeDieudonneColength.lean#L95-L103

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_3c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleLengthCompositionStatement
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentKernelEqCokerOmegaMapStatement
import Definitions.hex_d9.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueKernelOrderPPowerDegreeIsogenyStatement
import Definitions.hex_96.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasKernelOrderPPowerDegreeCompLeAddStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoIsogenyOmegaAndDualSurjectiveStatement
import Definitions.hex_54.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupExistsFactorThroughIsogenyStatement
import Definitions.hex_32.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelSupFrobeniusKernelStatement
import Definitions.hex_da.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsogenyHeightEqDualSameDegreeStatement
import Definitions.hex_38.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientPDivGroupClosedSubgroupPTorsionStatement
import Definitions.hex_be.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelDegreeLeDieudonneColengthOfHeightOneStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenousPDivGroupFinrankOmegaDualStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelDegreeLeDieudonneColength
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.ColengthDegree
variable {p : ℕ} [Fact p.Prime] (T : Theory p) {k : Type} [Field k] [CharP k p] [PerfectRing k p]
omit [PerfectRing k p]

theorem GlobalTheory.Dieu.ColengthDegree.one_le_deg {X Q : PDivGroup p k} (q₁ : X ⟶ Q) (q₁' : Q ⟶ X)
    (h1 : q₁ ≫ q₁' = (p : ℤ_[p]) • 𝟙 X) (h2 : q₁' ≫ q₁ = (p : ℤ_[p]) • 𝟙 Q)
    (hns : ¬ Function.Surjective (omegaMap X Q q₁)) (e₁ : ℕ) (he₁ : HasLogDeg q₁ e₁) : 1 ≤ e₁ := by sorry
