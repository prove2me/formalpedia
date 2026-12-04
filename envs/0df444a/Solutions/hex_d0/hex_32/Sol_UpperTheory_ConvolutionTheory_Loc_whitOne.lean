-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.Loc.whitOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:31:43.630365+00:00
-- url     : https://prove2.me/submissions/c214b4af-e52f-499a-84dc-e069c2f8f2e1

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_ed.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_WhitOne
import Theorems.hex_48.hex_93.Thm_PositivityTheory_rg_gu_whit_whitLeOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
theorem _root_.solution :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) E) V), IsSmooth π → π.IsIrreducible → ∀ ψ : AddChar E Circle, Continuous ψ → ψ ≠ 1 →
      Module.rank ℂ (TwJacquet π (unipB E (Fin n)) (GlobalTheory.LocGL.whitChar ψ n)) ≤ 1 := by
  intro E _ _ _ _ n V _ _ π hs hirr ψ hψc hψ1
  exact PositivityTheory.rg.gu.whit.whitLeOne E n ψ V π hs hirr hψc hψ1
end UpperTheory.ConvolutionTheory.Loc
