-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenerationOfH1GenAmple_smul_quot_96a39a4110ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:08.504903+00:00
-- url     : https://prove2.me/submissions/1aa92516-9baf-4cc2-8e17-741cbe065ddc

import Mathlib
import Definitions.hex_55.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsExtra
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_ae.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GeneratedVOfGeneratedMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenerationOfH1GenAmple
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenerationOfH1GenAmple
theorem _root_.solution (f : MRingOver S ι) (m : MRingOver S ι ⧸ V) : f • m = Ideal.Quotient.mk V f * m := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
  rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenerationOfH1GenAmple
