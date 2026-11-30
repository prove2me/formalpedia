-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.defs_of_shared
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:01:10.660123+00:00
-- url     : https://prove2.me/submissions/fb6eb73c-9cbc-4e31-be79-c7afd6e219ac

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
import Theorems.hex_1c.hex_31.Thm_Formalism_MainNotions_Inhab_kapISet_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : Consts) (Ce : ℝ) {R : Ranks} {sc : Scale}
    {Sc : ℝ} (hR : D.R = R) (hsc : L.sc = sc) (hSc : L.Sc = Sc) (hep : X.ep = epOf Ce R sc)
    (hk : X.kapI = kapIOf R sc Sc K) : EpDef X Ce ∧ KapIDef X K := by
  subst hR hsc hSc
  exact ⟨fun p => by rw [hep]; rfl, fun p n' TT a b => by rw [hk, kapISet_eq]; rfl⟩
end Formalism.MainNotions.Inhab
