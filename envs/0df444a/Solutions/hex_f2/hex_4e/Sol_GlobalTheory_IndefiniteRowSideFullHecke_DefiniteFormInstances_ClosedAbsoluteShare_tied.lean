-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances.ClosedAbsoluteShare.tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:28.02455+00:00
-- url     : https://prove2.me/submissions/98977e24-40c8-4d37-a1fc-f8d6f9df5b71

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
namespace GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances
namespace ClosedAbsoluteShare
theorem _root_.solution {𝒞 : FamClass} (h : ClosedAbsoluteShare 𝒞) : ClosedFamilySpectrumCondition 𝒞 := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨a, ha, fun e he hle => ?_⟩
  obtain ⟨K, hK⟩ := h e he hle
  exact ⟨K, fun Fm CH hc hL => hK Fm CH hc.1 hL⟩
end ClosedAbsoluteShare
end GlobalTheory.IndefiniteRowSideFullHecke.DefiniteFormInstances
