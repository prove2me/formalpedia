-- Prove2me | solution 2 for Formalism.RepresentationBoundsCohomology.SF.galois_theorem_third_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:57.919234+00:00
-- url     : https://prove2.me/submissions/078dd507-4deb-4a8d-906c-b0df790efe9b

import Definitions.hex_27.hex_b5.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisTheoremWithGenerator
import Definitions.hex_cd.hex_0b.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_TheoremFiveArbitraryGroup
import Definitions.hex_93.hex_22.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_GaloisThirdWithGenerator
import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Theorems.hex_2d.hex_30.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_theorem_third_form
import Theorems.hex_94.hex_b8.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_third_with_extension
import Theorems.hex_ed.hex_5e.Thm_Formalism_RepresentationBoundsCohomology_SF_galois_third_with_generator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution : GaloisTheoremThirdForm ∧ GaloisThirdWithExtension ∧ GaloisThirdWithGenerator := ⟨galois_theorem_third_form, galois_third_with_extension, galois_third_with_generator⟩
end Formalism.RepresentationBoundsCohomology.SF
