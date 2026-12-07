-- Prove2me | Theorems.hex_2d.hex_06.Thm_CompanionTheory_FamInh_ine_le_ker_iff
-- name    : CompanionTheory.FamInh.ine_le_ker_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:48.636602+00:00
-- url     : https://prove2.me/theorems/2d0625d1-519b-5738-83d3-5293c32d5d40
-- title:
--   Fam Inh: ine le ker iff
-- statement:
--   The Fam Inh construction uses the ine le ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PlaceSeparation/IsOpenQuotientMapArt0.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PlaceSeparation/IsOpenQuotientMapArt0.lean#L114-L127

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_30.hex_9b.Def_GroundTheory_GlobalFields_GlobalArtinMap_Kernel
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_9c.hex_87.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinA
import Definitions.hex_43.hex_4a.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_ArtinKer
import Definitions.hex_a5.hex_20.Def_CompanionTheory_AutomorphicTheory_PlaceSeparation_IsOpenQuotientMapArt0
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open CompanionTheory CompanionTheory.FamInh
variable (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {E Ω}
variable {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}

theorem CompanionTheory.FamInh.ine_le_ker_iff (L : IntermediateField E Ω) [FiniteDimensional E L] [IsAbelianGalois E L]
    {w : HeightOneSpectrum (𝓞 L)} (hw : IsPlaceOver A w) :
    (Ine (F := E) A).map (toAb E Ω) ≤ (res L).ker ↔ w.asIdeal.inertia (L ≃ₐ[E] L) = ⊥ := by sorry
