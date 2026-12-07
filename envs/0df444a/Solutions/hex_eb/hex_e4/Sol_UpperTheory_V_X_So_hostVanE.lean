-- Prove2me | solution 1 for UpperTheory.V.X.So.hostVanE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:28.885718+00:00
-- url     : https://prove2.me/submissions/c351871d-34ba-4d19-b08c-ce9e96b71189

import Definitions.hex_35.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoVanEOf
import Definitions.hex_d3.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLineZero
import Definitions.hex_54.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLineNeg
import Definitions.hex_4c.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_HostNumber
import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_37.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FrameClassOne
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_ab.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoHostVanE
import Theorems.hex_28.hex_cc.Thm_UpperTheory_V_UnitaryThreeInertia_frame_class_one
import Theorems.hex_7b.hex_8f.Thm_UpperTheory_V_X_So_lineNeg
import Theorems.hex_89.hex_af.Thm_UpperTheory_V_X_So_lineZero
import Theorems.hex_47.hex_e7.Thm_UpperTheory_V_X_So_vanEOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X
namespace UpperTheory.V.X.So
theorem _root_.solution : ∀ CK : ℝ, LemmaK CK → GlobalTheory.Published.PoitouTateDuality → LocalFinitenessK → LocalTateDualityK → LocalFiniteness → LocalTateDuality → LocalEulerChar → UnitaryThreeInertia.HostVanE := by
  intro CK hK hPT hLFK hLTDK hLF hLTD hLEC Ω _ _ _ l _ c N _ e ψ o₁ hD S A F hF
  apply So.vanEOf c.O _ _ _ F
  intro j hj s
  rcases hj.lt_or_eq with hlt | heq
  · exact So.lineNeg CK hK hPT hLFK hLTDK hLF hLTD hLEC Ω l c N e ψ S A F hD.e_pos hF j hlt s
  · subst heq
    exact So.lineZero c.O _ _ _ F (UnitaryThreeInertia.frame_class_one Ω c e ψ o₁ hD S A F hF) s
end UpperTheory.V.X.So
