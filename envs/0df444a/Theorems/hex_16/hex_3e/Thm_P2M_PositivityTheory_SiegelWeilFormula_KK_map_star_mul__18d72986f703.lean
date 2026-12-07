-- Prove2me | Theorems.hex_16.hex_3e.Thm_P2M_PositivityTheory_SiegelWeilFormula_KK_map_star_mul__18d72986f703
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KK_map_star_mul__18d72986f703
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:45:16.864484+00:00
-- url     : https://prove2.me/theorems/163ea353-9f81-571b-819e-874b6941627c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KK map star mul  18d72986f703: P2 M Positivity Theory Siegel Weil Formula KK map star mul  18d72986f703
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KK map star mul  18d72986f703 construction uses the P2 M Positivity Theory Siegel Weil Formula KK map star mul  18d72986f703 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CommuteOfUnitaryConjugate.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CommuteOfUnitaryConjugate.lean#L27-L28

import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KK_map_star_mul__18d72986f703 {ι : Type} [Fintype ι] (x y : Matrix ι ι ℂ) : (x * y).map star = x.map star * y.map star := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KK».«map_star_mul'» := P2M_PositivityTheory_SiegelWeilFormula_KK_map_star_mul__18d72986f703
