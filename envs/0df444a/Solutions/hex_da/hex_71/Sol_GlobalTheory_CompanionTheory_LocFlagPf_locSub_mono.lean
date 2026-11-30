-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocFlagPf.locSub_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:59:13.406775+00:00
-- url     : https://prove2.me/submissions/ecb3a945-0bd6-4ab4-b857-7aafa20180df

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocFlagPf
theorem _root_.solution (v : InfinitePlace E) {W W' : Submodule E (Fin n → E)} (h : W ≤ W') : locSub v W ≤ locSub v W' :=
  Submodule.span_mono (Set.image_mono h)
end GlobalTheory.CompanionTheory.LocFlagPf
