-- Prove2me | solution 1 for GlobalTheory.T.heis_mul_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:18.655491+00:00
-- url     : https://prove2.me/submissions/2de1b417-b85e-4ef6-8c2a-d25c6ded051e

import Mathlib
import Definitions.hex_39.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeis
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisMulHeisStatement
import Theorems.hex_6a.hex_5c.Thm_GlobalTheory_QhtUnip_heis_mul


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (m : ℕ) (a w a' w' : Fin m → R) (α α' : R),
    Heisenberg₂ a w α * Heisenberg₂ a' w' α' = Heisenberg₂ (a + a') (w + w') (α + α' + ∑ k, a k * w' k) := by
  first | exact @GlobalTheory.QhtUnip.heis_mul | exact GlobalTheory.QhtUnip.heis_mul | (intros; apply GlobalTheory.QhtUnip.heis_mul <;> assumption)
end _root_.GlobalTheory.T
