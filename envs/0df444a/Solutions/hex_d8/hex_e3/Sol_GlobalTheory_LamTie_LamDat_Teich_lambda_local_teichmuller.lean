-- Prove2me | solution 1 for GlobalTheory.LamTie.LamDat.Teich.lambda_local_teichmuller
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:34.339423+00:00
-- url     : https://prove2.me/submissions/b0aee73e-0a43-4da4-9c1b-784cedf57aa4

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
open GlobalTheory.LamTie.LamDat
variable {D : D7} (Z : LamDat D)
variable {Z}
namespace GlobalTheory.LamTie.LamDat
namespace Teich
theorem _root_.solution (h : Z.Teich) (l : ℕ) (j a : Fin D.R.m) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : OverP D.host D.host.pde w ∨ OverP D.host D.host.pde' w) {x : (w.adicCompletion D.host.E)ˣ}
    (hx : x ^ (Ideal.absNorm w.asIdeal - 1) = 1) :
    (Z.lam0 l j a).loc w x = (Z.C.mu0 j).loc w x * (Z.C.delAt l).loc w x := by
  unfold lam0
  rw [HChar.loc_mul, HChar.loc_mul, HChar.loc_inv, h a w hw x hx, inv_one, mul_one]
end Teich
end GlobalTheory.LamTie.LamDat
