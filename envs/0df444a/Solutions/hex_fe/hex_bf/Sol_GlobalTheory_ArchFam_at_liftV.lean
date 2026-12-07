-- Prove2me | solution 1 for GlobalTheory.ArchFam.at_liftV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:01:10.440057+00:00
-- url     : https://prove2.me/submissions/ec3add44-a708-4f98-8e10-2b18ff7b16ed

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompactStatement
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleFiniteFactorArchimedeanSchwartzStatement
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanLineIntertwinesRealSchrodinger
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory
open scoped SchwartzMap Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchFam
open scoped Matrix
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ArchFam
theorem _root_.solution {κ : Type} (y : κ → mixedEmbedding.mixedSpace F) : At (evI F) (liftV y) := by
  intro u hu
  have h : u.1 = 0 := (InfiniteAdeleRing.ringEquiv_mixedSpace F).map_eq_zero_iff.1 hu
  funext i
  refine Prod.ext ?_ ?_
  · change u.1 * _ = 0
    rw [h, zero_mul]
  · change u.2 * 0 = 0
    exact mul_zero _
end GlobalTheory.ArchFam
