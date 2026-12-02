-- Prove2me | solution 1 for Formalism.ExponentWindows.E.Prim.constant_model_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:16.339596+00:00
-- url     : https://prove2.me/submissions/df97fe2d-9b8a-4670-b9cb-b6cd5ca87fdf

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
import Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
import Theorems.hex_3f.hex_05.Thm_Formalism_ExponentWindows_E_Prim_dvd_ell
import Theorems.hex_a3.hex_7d.Thm_Formalism_ExponentWindows_E_Prim_unitDist
import Theorems.hex_6d.hex_6b.Thm_Formalism_ExponentWindows_E_Prim_coprimeRat_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.Prim
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.E.Prim
theorem _root_.solution {B : Base O} {ϖ : O} {e : ℕ} (he : 1 ≤ e) (ha : Associated (B.ℓ : O) (ϖ ^ e))
    (h3 : B.E3) (hℓ : 2 ≤ B.ℓ) {ell : ℕ} (hP : B.PShape ell) : DistinguishedFamily ϖ B.ℓ ell B.p := by
  refine ⟨fun s hs => unitDist (dvd_ell he ha) hP s hs, fun s _ s' _ hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨a, a', h'⟩ := coprimeRat_lt ha h3 hℓ h
    exact ⟨e, a, a', h'⟩
  · obtain ⟨a, a', h'⟩ := coprimeRat_lt ha h3 hℓ h
    exact ⟨e, a', a, by rw [add_comm]; exact h'⟩
end Formalism.ExponentWindows.E.Prim
