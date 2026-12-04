-- Prove2me | Theorems.hex_2e.hex_02.Thm_GlobalTheory_LatPlaneSplit_incM_vecMulVec_smul
-- name    : GlobalTheory.LatPlaneSplit.incM_vecMulVec_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:37:48.040272+00:00
-- url     : https://prove2.me/theorems/2e02009e-03c3-549f-a966-10b331920be3
-- title:
--   Lat Plane Split: inc M vec Mul Vec smul
-- statement:
--   The Lat Plane Split construction uses the inc M vec Mul Vec smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeElementDecompositionAlongPlane.lean#L15-L20

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeElementDecompositionAlongPlane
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
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LatPlaneSplit

theorem GlobalTheory.LatPlaneSplit.incM_vecMulVec_smul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {m k : ℕ} (s : E) (x : Fin m → E) (y : Fin k → E) :
    incM F (Matrix.vecMulVec (s • x) y) = Matrix.vecMulVec (incV F x) (incV F (s • y)) := by sorry
