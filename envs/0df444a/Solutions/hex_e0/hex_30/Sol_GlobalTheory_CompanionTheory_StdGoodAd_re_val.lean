-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdGoodAd.re_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:35:41.469963+00:00
-- url     : https://prove2.me/submissions/3c3eb331-792b-4b40-8466-4be2ca30d8c9

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.StdGoodAd
theorem _root_.solution (e : ι ≃ κ) (g : GL ι R) :
    ((re R e g : GL κ R) : Matrix κ κ R) = (g : Matrix ι ι R).submatrix e.symm e.symm := rfl
end GlobalTheory.CompanionTheory.StdGoodAd
