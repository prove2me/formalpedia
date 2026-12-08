-- Prove2me | solution 3 for GlobalTheory.UnitaryInjAtPlace.compFin_inclR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:54:58.578754+00:00
-- url     : https://prove2.me/submissions/1eabdce0-4b85-406f-9eb8-bdecf9c636bc

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_d8.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearRight
import Definitions.hex_e2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryDeterminedBySplitImage
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryInjAtPlace
open GlobalTheory.EmbChart GlobalTheory.LeviAtPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution (v : Pl F) (x : E) :
    compFin F E v (inclR (F := F) (AF F) x) = inclR (Fv F v) x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold inclR; first | rfl | omega | ring | norm_num | simp_all | grind)
