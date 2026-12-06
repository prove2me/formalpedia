-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechDeg.kap_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:31:15.124536+00:00
-- url     : https://prove2.me/submissions/ad436f0b-956d-4cfb-9a77-0f4658a4ba6a

import Mathlib
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_6d.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_TopRes
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_54.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GrCechFin
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_25.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CocycleZero
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_28.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIff
import Definitions.hex_f5.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CovGlue
import Theorems.hex_28.hex_2e.Thm_CrystallineSemistableComparison_P_mapH_bij
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechDeg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w w'
universe u v
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
namespace GlobalTheory.CompanionTheory.CechDeg
theorem _root_.solution (F : C ⥤ ModuleCat.{w} R) {P Q' : ObjectProperty C} {Q : ObjectProperty P.FullSubcategory}
    (h : ∀ T, Q T → Q' T.obj) (h' : ∀ T, Q' T → ∃ hp : P T, Q ⟨T, hp⟩) (n : ℕ) :
    Function.Bijective ((kap F h).pull n) := by
  let L : Q'.FullSubcategory ⥤ Q.FullSubcategory :=
    Q.lift (P.lift Q'.ι fun T => (h' _ T.property).choose) fun T => (h' _ T.property).choose_spec
  refine CrystallineSemistableComparison.P.mapH_bij (kap F h).hom (fun k => ⟨fun z z' e => funext fun s => ?_, fun w => ⟨fun s => w (s ⋙ L), ?_⟩⟩) n
  · exact congrFun e (s ⋙ L)
  · funext t
    rfl
end GlobalTheory.CompanionTheory.CechDeg
