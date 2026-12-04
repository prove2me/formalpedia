-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.mem_colN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:59:22.703076+00:00
-- url     : https://prove2.me/submissions/7949cf27-0f69-47fa-a021-9bfc184a359e

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_01.hex_8c.Thm_Formalism_IndefR_Seed_FrmC_mem_svN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E]
variable (O : Subring E) (n k a c : ℕ) (l1 l2 : E) (sc : ℕ → E) (pz : E)
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (hl1 : l1 ∈ O) (hl2 : l2 ∈ O) (hpz : pz ∈ O) (hsc : ∀ i, sc i ∈ O) (cc r : ℕ) :
    colN k a c l1 l2 sc pz cc r ∈ O := by
  have hs : ∀ p r, svN p (1 : E) r ∈ O := fun p r => mem_svN O O.one_mem p r
  unfold colN
  split_ifs
  · exact hs _ _
  · refine O.mul_mem (hsc _) ?_
    unfold adaptedVectorOnIndices
    split_ifs
    · exact O.add_mem (hs _ _) (hs _ _)
    · exact mem_svN O hpz _ _
    · exact O.sub_mem (O.mul_mem hl1 (hs _ _)) (O.mul_mem hl2 (hs _ _))
  · exact hs _ _
end Formalism.IndefR.Seed.FrmC
