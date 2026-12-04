-- Prove2me | Theorems.hex_02.hex_8e.Thm_P2M_GlobalTheory_Dict_ThRead_theta_smul__32d838f482cd
-- name    : P2M_GlobalTheory_Dict_ThRead_theta_smul__32d838f482cd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:04:33.343864+00:00
-- url     : https://prove2.me/theorems/028e9207-b57b-50a4-9614-1fc04038cff3
-- title:
--   P2 M Global Theory Dict Th Read theta smul  32d838f482cd: P2 M Global Theory Dict Th Read theta smul  32d838f482cd
-- statement:
--   The P2 M Global Theory Dict Th Read theta smul  32d838f482cd construction uses the P2 M Global Theory Dict Th Read theta smul  32d838f482cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ReadingEqThP.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ReadingEqThP.lean#L62-L75

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_5e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueNaturalAlgebraMap
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleMemSec
import Definitions.hex_17.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaValueExistsUniqueOfChartIndependence
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_6d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplOfSelfDual
import Definitions.hex_a3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalTheta
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_f0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProdLevelOneThetaEqVacuumTheta
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ReadingEqThP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ThRead

theorem P2M_GlobalTheory_Dict_ThRead_theta_smul__32d838f482cd {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
    (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (C : ℂ) (φ : TF n g)
    (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) (x : Frame X.Ψ r)
    (h : AnalyticOnNhd ℂ (thA X bas idx φ x) Set.univ) :
    thP X hr bas idx (C • φ) P x = C * thP X hr bas idx φ P x := by sorry

alias «GlobalTheory».«Dict».«ThRead».«theta_smul₂» := P2M_GlobalTheory_Dict_ThRead_theta_smul__32d838f482cd
