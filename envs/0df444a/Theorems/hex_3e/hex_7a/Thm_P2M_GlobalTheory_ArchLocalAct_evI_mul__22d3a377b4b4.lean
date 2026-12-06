-- Prove2me | Theorems.hex_3e.hex_7a.Thm_P2M_GlobalTheory_ArchLocalAct_evI_mul__22d3a377b4b4
-- name    : P2M_GlobalTheory_ArchLocalAct_evI_mul__22d3a377b4b4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:46:22.397152+00:00
-- url     : https://prove2.me/theorems/3e7a4c72-7151-584a-a9e2-b6c1dc4dd38e
-- title:
--   P2 M Global Theory Arch Local Act ev I mul  22d3a377b4b4: P2 M Global Theory Arch Local Act ev I mul  22d3a377b4b4
-- statement:
--   The P2 M Global Theory Arch Local Act ev I mul  22d3a377b4b4 construction uses the P2 M Global Theory Arch Local Act ev I mul  22d3a377b4b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchOperatorCompactUnitaryW.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArchOperatorCompactUnitaryW.lean#L34-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_a3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergCommutingOperatorBlindToArchimedeanFibStatement
import Definitions.hex_17.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSchwartzArchimedeanSliceAdelicSchwartz
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwarStatement
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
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
open scoped Classical
open GlobalTheory GlobalTheory.ArchLocalAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_ArchLocalAct_evI_mul__22d3a377b4b4 (a b : AF F) : evI F (a * b) = evI F a * evI F b := by sorry

alias «GlobalTheory».«ArchLocalAct».«evI_mul'» := P2M_GlobalTheory_ArchLocalAct_evI_mul__22d3a377b4b4
