-- Prove2me | Theorems.hex_1d.hex_b6.Thm_GlobalTheory_VdmCore_tendsto_vdmVal
-- name    : GlobalTheory.VdmCore.tendsto_vdmVal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:58:26.099484+00:00
-- url     : https://prove2.me/theorems/1db63b33-d0cb-5acc-b5b4-2c46782f9f96
-- title:
--   Vdm Core: tendsto vdm Val
-- statement:
--   The Vdm Core construction uses the tendsto vdm Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeValueTendstoChern.lean#L30-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeValueTendstoChern.lean#L30-L94

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_45.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermFormulaStatement
import Definitions.hex_10.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMaximalIdealOfTop
import Definitions.hex_cd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTermTendstoZeroStatement
import Definitions.hex_67.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndIsPrincipalPol
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanValueLimitDegreeStatement
import Definitions.hex_75.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolySumPowFibrePoint
import Definitions.hex_4e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterNumRedCloPull
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosureOfCoheightField
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDualEigOfHasDual
import Definitions.hex_54.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbeddingStatement
import Definitions.hex_e1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermSumLocalEqGlobalStatement
import Definitions.hex_11.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeValueTendstoChern
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.VdmCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.VdmCore.tendsto_vdmVal : GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH →
    RegularAlteration → GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.Ch2HodgeVanishes → ∀ r : ℝ, Ch2Const r →
    OnObj fun D O _ _ _ _ => Tendsto (vdmVal O.Y) atTop
      (𝓝 (r * O.Y.chern (lamA D.what₂.Tau O.Y.N O.Y.j ^ dimGr D.what₂.Tau O.Y.N O.Y.j *
        vdmCl D.what₂.Tau O.Y.N O.Y.j))) := by sorry
