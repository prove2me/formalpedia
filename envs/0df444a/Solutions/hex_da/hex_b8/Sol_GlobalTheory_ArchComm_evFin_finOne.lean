-- Prove2me | solution 1 for GlobalTheory.ArchComm.evFin_finOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:48.07073+00:00
-- url     : https://prove2.me/submissions/54e8bcaa-66f7-4289-a3cd-9e8574cd1836

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructureStatement
import Definitions.hex_cb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedean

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
noncomputable section
open GlobalTheory GlobalTheory.ArchComm
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ArchComm
theorem _root_.solution (v : Pl F) : evFin F v finOne = 1 := by
  show evalV F v (sndA F finOne) = 1
  have : sndA F (finOne (F := F)) = 1 := rfl
  rw [this, map_one]
end GlobalTheory.ArchComm
