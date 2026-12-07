-- Prove2me | Theorems.hex_0e.hex_58.Thm_P2M_GlobalTheory_RealLift_FirstLine_incM_map_piInf__bfd68ab02295
-- name    : P2M_GlobalTheory_RealLift_FirstLine_incM_map_piInf__bfd68ab02295
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:08:25.660754+00:00
-- url     : https://prove2.me/theorems/0e58771c-842c-59e5-be0d-e9b965af12ca
-- title:
--   P2 M Global Theory Real Lift First Line inc M map pi Inf  bfd68ab02295: P2 M Global Theory Real Lift First Line inc M map pi Inf  bfd68ab02295
-- statement:
--   The P2 M Global Theory Real Lift First Line inc M map pi Inf  bfd68ab02295 construction uses the P2 M Global Theory Real Lift First Line inc M map pi Inf  bfd68ab02295 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilModelLineActionExists.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilModelLineActionExists.lean#L29-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_11.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFirstOfLieSecond
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchrodingerMapExistsOfArchHeisenbergDerivaStatement
import Definitions.hex_44.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFockVacuumLineUniqueOfHeisenbergDerivatiStatement
import Definitions.hex_61.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialSpaceEqFockImageOfArchLawsStatement
import Definitions.hex_8e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParamSubgroupGeneratorsExistStatement
import Definitions.hex_a7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieScalarStatement
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilModelLineActionExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.FirstLine
open scoped Matrix Classical
open Formalism.BasicNotions.TH
open GlobalTheory.RealLift GlobalTheory.RealLift.LieFirstPf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_RealLift_FirstLine_incM_map_piInf__bfd68ab02295 {n m : Type} (J : Matrix n m E) {w : InfinitePlace F} (τ : EmbOver E w) :
    (incM F J).map (piInf τ) = J.map τ.1 := by sorry

alias «GlobalTheory».«RealLift».«FirstLine».«incM_map_piInf'» := P2M_GlobalTheory_RealLift_FirstLine_incM_map_piInf__bfd68ab02295
