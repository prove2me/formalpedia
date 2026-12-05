-- Prove2me | solution 1 for GlobalTheory.T.bounded_adeles_subring
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:32:36.047669+00:00
-- url     : https://prove2.me/submissions/b83a1a2f-7e59-4235-80f6-0b17cbf0ed91

import Mathlib
import Definitions.hex_e7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesSubring
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesSubringStatement
import Theorems.hex_1f.hex_cb.Thm_GlobalTheory_BddAdeleRing_exists_subring_eq_bdd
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
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type), ∃ R : Subring (ι → AE F E), (R : Set (ι → AE F E)) = Bdd F E ι := by
  first | exact @GlobalTheory.BddAdeleRing.exists_subring_eq_bdd | exact GlobalTheory.BddAdeleRing.exists_subring_eq_bdd | (intros; apply GlobalTheory.BddAdeleRing.exists_subring_eq_bdd <;> assumption)
