-- Prove2me | solution 1 for P2M_GlobalTheory_Tow_IsCompFn_map__f3839b3bdf8a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:23.306228+00:00
-- url     : https://prove2.me/submissions/171e9ce7-c76f-4ade-8bfd-040d9a122d8f

import Mathlib
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CompIntField
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsLevDatHalfLatInd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.NX
open scoped TensorProduct
open Classical
open GlobalTheory GlobalTheory.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Tow
namespace IsCompFn
theorem _root_.solution {E : ExpSet D} {N : ℕ} {c c' : GA D E.W → ℂ} (h : IsCompFn E N c) (h' : IsCompFn E N c')
    (f : ℂ → ℂ → ℂ) : IsCompFn E N fun g => f (c g) (c' g) :=
  ⟨fun g g' e => by rw [h.det g g' e, h'.det g g' e], fun γ hγ g => by rw [h.left γ hγ, h'.left γ hγ],
    fun u hu g => by rw [h.arch u hu, h'.arch u hu], fun κ hκ g => by rw [h.right κ hκ, h'.right κ hκ]⟩
end IsCompFn
end GlobalTheory.Tow
