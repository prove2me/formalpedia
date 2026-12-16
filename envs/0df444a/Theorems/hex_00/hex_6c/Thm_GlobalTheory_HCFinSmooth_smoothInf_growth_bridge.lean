-- Prove2me | Theorems.hex_00.hex_6c.Thm_GlobalTheory_HCFinSmooth_smoothInf_growth_bridge
-- name    : GlobalTheory.HCFinSmooth.smoothInf_growth_bridge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:40:53.403781+00:00
-- url     : https://prove2.me/theorems/006c05c9-5d66-59be-babb-54340327a568
-- title:
--   HCFin Smooth: smooth Inf growth bridge
-- statement:
--   The HCFin Smooth construction uses the smooth Inf growth bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothModerateGrowthArchimedeanRestriction.lean#L146-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothModerateGrowthArchimedeanRestriction.lean#L146-L176

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_58.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedRepLocalFactorFirst
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_5b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryGroupTwoModelsRationalRealUnipotentDictio
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModerateGrowthArchimedeanRestriction
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HCFinSmooth
open Formalism.MainNotions.S (AutInst uMat)

theorem GlobalTheory.HCFinSmooth.smoothInf_growth_bridge : ∀ (I : Formalism.MainNotions.S.AutInst) (s : I.E →ₐ[I.F] I.E) (hs : s = I.cm.sig) (φ : GlobalTheory.AdelicU.GAd s I.J → ℂ), GlobalTheory.SiegelSet.IsSmoothModerate s I.J φ → ∀ xf : I.Gf, GlobalTheory.Dec.SmoothInf I (fun y => φ (GlobalTheory.HCFinU.bridgeS I s hs (y, xf))) ∧ ∃ C N : ℝ, ∀ y, ‖φ (GlobalTheory.HCFinU.bridgeS I s hs (y, xf))‖ ≤ C * Real.exp (N * GlobalTheory.Dec.dSum I y) := by sorry
