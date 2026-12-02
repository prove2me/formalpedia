-- Prove2me | solution 1 for Formalism.HC.TiedAll.tiedEvOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:39:29.019751+00:00
-- url     : https://prove2.me/submissions/5ae04027-54f2-4e0d-9570-1dc735044f74

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC
variable {Fam : ℝ → Type 1} (core : ∀ {eps : ℝ}, Fam eps → FamCore eps)
  (Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop)
variable {TransportedAlt : Type} (P : ∀ {eps : ℝ}, Fam eps → TransportedAlt → Prop) (HypV : ∀ {eps : ℝ}, FamCore eps → Prop)
variable {core Tied P HypV}
namespace Formalism.HC
namespace TiedAll
theorem _root_.solution {Λ : Level} (h : TiedAll @core @Tied Λ) : ChebyshevInequalityEventual @core @Tied Λ := by
  obtain ⟨eD, eL, ε₁, h1, h⟩ := h
  refine ⟨eD, eL, ε₁, h1, fun eps a b => ?_⟩
  obtain ⟨Fm, c, ⟨y, d⟩, K, cHH, eK, CL, x0, e⟩ := h eps a b
  exact ⟨Fm, c, K, cHH, eK, CL, max y x0, fun x hx => e x (le_of_max_le_right hx) (d x (le_of_max_le_left hx))⟩
end TiedAll
end Formalism.HC
