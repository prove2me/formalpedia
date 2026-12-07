-- Prove2me | solution 1 for GlobalTheory.FinComm.VacLaw.evFin_atPlace_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:59:55.74619+00:00
-- url     : https://prove2.me/submissions/a5baeacb-43f6-43c0-a4e3-328ff77ebe58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_59.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorMemSchwartzAdelicStatement
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_94.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeScalarAction
import Theorems.hex_d3.hex_c8.Thm_GlobalTheory_EmbChart_atPlace_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.VacLaw
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.FinComm.VacLaw
theorem _root_.solution {v u : Pl F} (h : u ≠ v) (a : Fv F v) : evFin F u (GlobalTheory.EmbChart.atPlace v a) = 0 := by
  rw [GlobalTheory.EmbChart.atPlace_apply]
  exact evalV_singleFin_ne h a
end GlobalTheory.FinComm.VacLaw
