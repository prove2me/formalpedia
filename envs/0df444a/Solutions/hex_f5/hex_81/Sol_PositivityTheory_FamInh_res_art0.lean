-- Prove2me | solution 1 for PositivityTheory.FamInh.res_art0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:28.080837+00:00
-- url     : https://prove2.me/submissions/d70833c7-4ffb-470c-aa60-f2b004c1ad59

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_b1.hex_77.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinA
import Definitions.hex_30.hex_f5.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_ArtinKer
import Definitions.hex_ab.hex_85.Def_Development_WeilBound_CoreStatements_PlaceConnectedComponents_IsOpenQuotientMapArt0
import Theorems.hex_0b.hex_ad.Thm_PositivityTheory_FamInh_localIdele_eq
import Theorems.hex_e4.hex_81.Thm_GroundTheory_Global_restrictAb_artinMap_finiteEmbedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 Formalism.L2.Host GlobalTheory.HeckeGal
open GroundTheory.LocalField GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory PositivityTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
namespace PositivityTheory.FamInh
theorem _root_.solution (L : IntermediateField E Ω) [FiniteDimensional E L] [IsAbelianGalois E L]
    (v : HeightOneSpectrum (𝓞 E)) (x : (v.adicCompletion E)ˣ) :
    res L (art0 E Ω (localIdele E v x)) = localSymbol L v x := by
  rw [← restrictAb_artinMap_finiteEmbedding L v x, localIdele_eq]
  exact congrArg (restrictAb L (le_maximalAbelianExtension L))
    ((topologicalAbelianizationEquiv E Ω).apply_symm_apply _)
end PositivityTheory.FamInh
