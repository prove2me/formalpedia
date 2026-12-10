-- Prove2me | Theorems.hex_07.hex_33.Thm_GlobalTheory_PointSig_rTau_patPoint
-- name    : GlobalTheory.PointSig.rTau_patPoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:53:19.105115+00:00
-- url     : https://prove2.me/theorems/073309c0-e3b9-50d2-8474-4b916f76922f
-- title:
--   Point Sig: r Tau pat Point
-- statement:
--   The Point Sig construction uses the r Tau pat Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSigFramesPatPoint.lean#L212-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSigFramesPatPoint.lean#L212-L232

import Mathlib
import Definitions.hex_8e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairTAdjTLeft
import Definitions.hex_40.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAtPoint
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFinrankOfCokernel
import Definitions.hex_1a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasis
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_15.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsUnivRingBc
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_82.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_UnivChartLoc
import Definitions.hex_47.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSigFramesPatPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.PointMap
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PointSig
open GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [IsAlgClosed C] {v : Valuation C ℝ≥0} {O : Type}
  [CommRing O] [Algebra O C] (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C)
open Classical

theorem GlobalTheory.PointSig.rTau_patPoint (T : PAT H (Sp (𝓞 K))) {ρ : 𝓞 K} {p q : ℕ} (hT : HasType H T.t.act ρ p q) (τ : 𝓞 E →+* O) :
    letI := H.starRing
    AvDefs.rTau (patPoint hv ε i T).Gt (patPoint hv ε i T).oGt τ =
      if algebraMap O C (τ H.rt) = i (ρ : K) then p else q := by sorry
