-- Prove2me | solution 1 for Formalism.L2.SG.SplitPrimeNormLemmas.settingExists_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:12:07.969236+00:00
-- url     : https://prove2.me/submissions/4b7fee92-6509-4a3b-bdda-72e3168e224a

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.SplitPrimeNormLemmas
open Formalism.L2.SG.ConcreteSettingExists
variable (D : D7)
namespace Formalism.L2.SG.SplitPrimeNormLemmas
theorem _root_.solution (hC : CoefWeightedLoc) (h1 : InstExists D) (h2 : LatExists D) (h3 : PsiExists D)
    (h4 : RefExists D) (h5 : XuExists D) (h6 : BunExists D) (h7 : PiExists D) (h8 : MuExists D)
    (h9 : WExists D) (h10 : MExists D) : ConcreteSettingExists D := by
  intro hG
  obtain ⟨A⟩ := h1
  obtain ⟨L⟩ := h2
  obtain ⟨P⟩ := h3 A
  obtain ⟨Rf⟩ := h4 A L
  obtain ⟨Xu⟩ := h5 A L Rf
  obtain ⟨Bu⟩ := h6 hC hG A L P Rf
  obtain ⟨Pi⟩ := h7 A L
  obtain ⟨Mu⟩ := h8 A L
  obtain ⟨Wb, hW⟩ := h9 hG A L P Rf Xu Bu Pi Mu
  obtain ⟨Mb, hb, hM⟩ := h10 A L P Rf Xu Bu Pi Mu Wb
  exact ⟨mk A L P Rf Xu Bu Pi Mu Wb Mb, hb, hM, hW Mb, Bu.ph_int⟩
end Formalism.L2.SG.SplitPrimeNormLemmas
