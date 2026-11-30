-- Prove2me | Theorems.hex_41.hex_16.Thm_P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_hm___7301f141a4f9
-- name    : P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_hm___7301f141a4f9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:56.54139+00:00
-- url     : https://prove2.me/theorems/411645b3-aec9-582e-af89-e2c4e5da19eb
-- title:
--   P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf hm   7301f141a4f9: P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf hm   7301f141a4f9
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf hm   7301f141a4f9 construction uses the P2 M Lateral Theory Cohomological Purity Tube Cut Hom Loc Pf hm   7301f141a4f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHomLocPf.lean#L70-L75

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_f6.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHomLocPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
open LateralTheory.CohomologicalPurity.TubeCut.HomLocPf
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_hm___7301f141a4f9 {K L : PCx R} (φ : K ⟶ L) (n : ℕ) (T : Scheme.{0}ᵒᵖ) (y) :
    ((HomologicalComplex.homologyMap φ n).app T).hom (((K.homologyπ n).app T).hom y) =
      ((L.homologyπ n).app T).hom (((HomologicalComplex.cyclesMap φ n).app T).hom y) := by sorry

alias «LateralTheory».«CohomologicalPurity».«TubeCut».«HomLocPf».«hm_π» := P2M_LateralTheory_CohomologicalPurity_TubeCut_HomLocPf_hm___7301f141a4f9
