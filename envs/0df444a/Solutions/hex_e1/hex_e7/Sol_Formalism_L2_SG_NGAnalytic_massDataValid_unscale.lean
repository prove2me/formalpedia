-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.massDataValid_unscale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:02:50.788196+00:00
-- url     : https://prove2.me/submissions/90231213-5a63-4a39-9cff-3e264ffa220f

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_60.hex_5f.Thm_Formalism_L2_SG_NGAnalytic_normInputs_unscale
import Theorems.hex_18.hex_04.Thm_Formalism_L2_SG_NGAnalytic_frameInputs_unscale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word} {P : Type} [Fintype P]
    {κ : ℝ} (hκ : 0 < κ) {B : S3.MassData P} {Irat Ire : ℝ} (h : MassDataAdmissible X Y u u' B Irat Ire) :
    MassDataAdmissible X Y u u' (unscale κ B) (Irat * κ) (Ire * κ) := by
  unfold MassDataAdmissible at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, normInputs_unscale hκ h3, frameInputs_unscale h4⟩
end Formalism.L2.SG.NGAnalytic
