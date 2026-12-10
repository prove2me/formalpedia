-- Prove2me | Theorems.hex_33.hex_a9.Thm_GlobalTheory_JacBridge_det_of_isUnipStd
-- name    : GlobalTheory.JacBridge.det_of_isUnipStd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T06:41:21.401771+00:00
-- url     : https://prove2.me/theorems/33a9c582-fd40-5898-90ca-41ff9067c71c
-- title:
--   Jac Bridge: det of is Unip Std
-- statement:
--   The Jac Bridge construction uses the det of is Unip Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGoodPlaceIntertwiner.lean#L42-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGoodPlaceIntertwiner.lean#L42-L50

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
import Definitions.hex_fa.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptQ
import Definitions.hex_e2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearBarGoodPlaceStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfCartan
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdeleComponentsAtPlaceStatement
import Definitions.hex_60.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearFunctionalTripleAtGoodPlace
import Definitions.hex_f9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleTranslateEquivariant
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneLocalIdeleCharacterCompatStatement
import Definitions.hex_bf.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFunctionalTripleSchwartzEvaluationStatement
import Definitions.hex_12.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGoodPlaceIntertwiner
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.JacBridge
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FullRankCoinv

theorem GlobalTheory.JacBridge.det_of_isUnipStd {k : Type} [Field k] {d : ℕ} (u : GL (Fin d) k) (hu : GlobalTheory.JacBlock₂.IsUnipStd u) :
    (u.1).det = 1 := by sorry
