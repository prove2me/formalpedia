-- Prove2me | solution 2 for GlobalTheory.VacLine.evFin_mkPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:54:44.366434+00:00
-- url     : https://prove2.me/submissions/7fda950c-2eea-4923-a665-d4768e767901

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.VacLine
variable {F : Type} [Field F] [NumberField F]
theorem solution {κ : Type} (x : κ → mixedEmbedding.mixedSpace F) (y : κ → Af F) (i : κ) (v : Pl F) :
    evFin F v (mkPt x y i) = evalV F v (y i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
