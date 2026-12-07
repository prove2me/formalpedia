-- Prove2me | Theorems.hex_41.hex_01.Thm_GlobalTheory_AboveL_IwaFix_fixed_iwahori_ne_bot_of_twist
-- name    : GlobalTheory.AboveL.IwaFix.fixed_iwahori_ne_bot_of_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:33:28.247477+00:00
-- url     : https://prove2.me/theorems/410170e7-5e70-506c-93b9-84a909b1a8dc
-- title:
--   Iwa Fix: fixed iwahori ne bot of twist
-- statement:
--   The Iwa Fix construction uses the fixed iwahori ne bot of twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FixedIwahoriNeBotOfTwist.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FixedIwahoriNeBotOfTwist.lean#L28-L42

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_4e.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialOfCountZero
import Definitions.hex_35.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPotCrysAtOfMono0
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_4f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BzfinHolds
import Definitions.hex_cc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricLemmaFiltrationHolds
import Definitions.hex_34.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GeometricLemmaOfFiltration
import Definitions.hex_1c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskyGrothendieckPolynomialRingOfSegments
import Definitions.hex_b0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentRepresentation
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_d6.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_d7.hex_93.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegmentRepresentation
import Definitions.hex_9c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FixedIwahoriNeBotOfTwist
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
open GlobalTheory GlobalTheory.AboveL GlobalTheory.AboveL.IwaFix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL

theorem GlobalTheory.AboveL.IwaFix.fixed_iwahori_ne_bot_of_twist {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin n) k) V} {ρ' : Representation ℂ (GL (Fin n) k) W} (s : ℂ)
    (T : (twist ρ (detChar (Fin n) (absPow k s))).Equiv ρ') (h : fixed ρ' (iwahori k (Fin n)) ≠ ⊥) :
    fixed ρ (iwahori k (Fin n)) ≠ ⊥ := by sorry
