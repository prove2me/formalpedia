-- Prove2me | Theorems.hex_1a.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ea_BU
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.ea_BU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:09.214177+00:00
-- url     : https://prove2.me/theorems/1a4fe415-09d9-5ab5-9ee4-e033c29953ae
-- title:
--   Pf: ea BU
-- statement:
--   The Pf construction uses the ea BU property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean#L224-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EaGeCOfNorm.lean#L224-L239

import Definitions.hex_16.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaRestSExpVOf
import Definitions.hex_51.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaNuTwoLeOne
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] {X : Sys p}
attribute [instance] ea_NormExt.nf ea_NormExt.um ea_NormExt.a0 ea_NormExt.ac ea_NormExt.tw

theorem Formalism.MainNotions.FormalGroupSystem.Pf.ea_BU (D : Formalism.BasicNotions.D7) (Y : Pend X) (hNm : ea_RestNorm Y) (hS : ea_RestSU X Y) (hJ : ea_BrJet X)
    (hSc : ea_BrScale X) (hC : ea_BrClass X) (hN : ea_BrNum X) : RestBU X Y D := by sorry
