-- Prove2me | solution 1 for PositivityTheory.ThKH.Locpair.in_locW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:03.375485+00:00
-- url     : https://prove2.me/submissions/08607edc-2104-4b8a-a8ce-e6605b2ba347

import Definitions.hex_52.hex_52.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_LocalDef
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_5b.hex_79.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LocpairAlg
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_EmbChart_compFin_tensAt
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_fe.hex_ce.Thm_GlobalTheory_EmbChart_tensAt_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Locpair
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt tensAt_tmul compFin_tensAt tensAt_mul_right)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} (v : Pl F)
variable {α β ν κ : Type}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
variable {v}
omit [Fintype κ]
namespace PositivityTheory.ThKH.Locpair
theorem _root_.solution (w : (κ → AF F) × (κ → AF F)) :
    (inA κ v (locW v w).1, inA κ v (locW v w).2) = atPlace v (1 : Fv F v) • w := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change atPlace v (evFin F v (w.1 i)) = atPlace v 1 * w.1 i
    rw [atPlace_mul_right, one_mul]
  · change atPlace v (evFin F v (w.2 i)) = atPlace v 1 * w.2 i
    rw [atPlace_mul_right, one_mul]
end PositivityTheory.ThKH.Locpair
