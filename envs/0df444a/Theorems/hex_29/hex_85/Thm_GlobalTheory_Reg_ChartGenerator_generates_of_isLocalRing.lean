-- Prove2me | Theorems.hex_29.hex_85.Thm_GlobalTheory_Reg_ChartGenerator_generates_of_isLocalRing
-- name    : GlobalTheory.Reg.ChartGenerator.generates_of_isLocalRing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:11:14.679808+00:00
-- url     : https://prove2.me/theorems/2985acbd-1242-4184-b734-789b927592fe
-- title:
--   Chart Generator: generates of is Local Ring
-- statement:
--   The Chart Generator construction uses the generates of is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsChartGeneratorPullbackGeneratesFibre.lean#L62-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsChartGeneratorPullbackGeneratesFibre.lean#L62-L94

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFibreSectionNowhereZeroOfPullbackTriple
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartGenerator
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.SectionBaseChange GlobalTheory.SecTransport GlobalTheory.Frames

theorem GlobalTheory.Reg.ChartGenerator.generates_of_isLocalRing (hT : SecTwistSt) {S : Scheme.{0}} (P : PolAV S) (C : Type) [CommRing C] [IsLocalRing C]
    (t : Sp C ⟶ S) (θ : (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).Sec)
    (hθ : ∃ y, (fst (Over.mk t) P.A).left y = IsLocalRing.closedPoint C ∧ y ∈ nonzeroLocus θ)
    (s : (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).Sec) :
    ∃! a : C, ∀ j, ∀ y ∈ (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).U j,
      gs (𝟙 _) y _ (s.f j) = cst (fst (Over.mk t) P.A).left y a * gs (𝟙 _) y _ (θ.f j) := by sorry
