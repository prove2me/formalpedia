-- Prove2me | solution 1 for GlobalTheory.QTw.RescTest.qpin_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:55:51.743568+00:00
-- url     : https://prove2.me/submissions/0f64c080-bb2b-473e-a276-aea9be04ccff

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombSmulLeft
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.QPl GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QTw GlobalTheory.QTw.RescTest
variable {D : D7} {c : Comm D} {t : Tup c}
namespace GlobalTheory.QTw.RescTest
theorem _root_.solution {v : VCom c} {w : VTup t} (h : QPin v w) : QPin v (free w) := by
  obtain ⟨F, h⟩ := h
  exact ⟨F, h.inj, h.places, h.kom, h.mid, h.lastc, h.eQ, h.eQT, h.dQ, h.ε, h.εT, h.FY, h.cQ⟩
end GlobalTheory.QTw.RescTest
