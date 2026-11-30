-- Prove2me | solution 1 for LateralTheory.E.SpecLimPf.gam_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:40.400002+00:00
-- url     : https://prove2.me/submissions/c024a1d1-c285-423f-b2ad-f452485d7e54

import Definitions.hex_0d.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_SpectrumLimits
import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SpecLimPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SpecLimPf
open LateralTheory.E.LevelsGenPf
namespace LateralTheory.E.SpecLimPf
theorem _root_.solution {T : Scheme.{0}} {R : Type} [CommRing R] {x y : T ⟶ Spec (CommRingCat.of R)}
    (h : gam x = gam y) : x = y := by
  apply (ΓSpec.adjunction.homEquiv T (op (CommRingCat.of R))).symm.injective
  apply Opposite.unop_injective
  exact CommRingCat.hom_ext h
end LateralTheory.E.SpecLimPf
