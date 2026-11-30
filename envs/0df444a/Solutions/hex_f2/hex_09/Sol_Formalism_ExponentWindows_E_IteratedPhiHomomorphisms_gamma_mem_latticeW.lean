-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.gamma_mem_latticeW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:26:32.413811+00:00
-- url     : https://prove2.me/submissions/5e308cf1-44fa-4ea8-b39d-ee3c7b665721

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_bd.hex_9b.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_sm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
theorem _root_.solution (L : Lat B n V) (c : ZMod n) (ell : ℕ) (Λ : PowerSeries O) (h : L.GammaCongruentArc c ell Λ) :
    ∀ w ∈ L.W c ell Λ, L.γ c w ∈ L.W c ell Λ := by
  intro w hw
  have : L.γ c w = (L.γ c w - w) + w := by abel
  rw [this]
  exact (L.W c ell Λ).add_mem (sm_le _ _ (h w hw)) hw
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
