-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.F.Fm.finFn_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:49:21.24137+00:00
-- url     : https://prove2.me/submissions/e2a5b74f-1e8a-458a-827a-ffb816053dd3

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_47.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyMemKGL
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Fm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
theorem solution (S : Set (Pl E)) (φ₁ φ₂ : ∀ w : Pl E, LF a b w) (y : Gf E a b) :
    finFn S φ₁ φ₂ y = ∏ᶠ w ∈ S, fac φ₁ φ₂ y w := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
