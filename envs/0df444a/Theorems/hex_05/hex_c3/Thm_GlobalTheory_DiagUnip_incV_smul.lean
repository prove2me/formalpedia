-- Prove2me | Theorems.hex_05.hex_c3.Thm_GlobalTheory_DiagUnip_incV_smul
-- name    : GlobalTheory.DiagUnip.incV_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:51.391866+00:00
-- url     : https://prove2.me/theorems/05c34793-7bbd-5f65-8ef3-87be92e16296
-- title:
--   Diag Unip: inc V smul
-- statement:
--   The Diag Unip construction uses the inc V smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionIsPair.lean#L79-L81

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionIsPair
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
open GlobalTheory GlobalTheory.DiagUnip
open Matrix

theorem GlobalTheory.DiagUnip.incV_smul {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k : ℕ} (e : E) (a : Fin k → E) :
    incV F (e • a) = inclR (F := F) (AF F) e • incV F a := by sorry
