-- Prove2me | solution 1 for GlobalTheory.T.const_mem_bounded_adeles
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:30:39.062954+00:00
-- url     : https://prove2.me/submissions/67f422c4-ca25-4770-a8ae-baf1dc38ec23

import Mathlib
import Definitions.hex_77.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstMemBoundedAdeles
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstMemBoundedAdelesStatement
import Theorems.hex_1f.hex_b9.Thm_GlobalTheory_ConstBdd_const_mem_Bdd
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type) (e : E), (fun _ : ι => inclR (F := F) (AF F) e) ∈ Bdd F E ι := by
  first | exact @GlobalTheory.ConstBdd.const_mem_Bdd | exact GlobalTheory.ConstBdd.const_mem_Bdd | (intros; apply GlobalTheory.ConstBdd.const_mem_Bdd <;> assumption)
