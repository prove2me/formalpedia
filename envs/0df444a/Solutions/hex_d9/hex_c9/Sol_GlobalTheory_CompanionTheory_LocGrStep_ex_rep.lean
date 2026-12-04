-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocGrStep.ex_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:34:04.183435+00:00
-- url     : https://prove2.me/submissions/89baa54d-ac91-476d-a71f-ce617d768c5f

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_ae.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRestrictionCocycle
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_sum
import Theorems.hex_6a.hex_38.Thm_GlobalTheory_CompanionTheory_CocProd_rep_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocGrStep
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
variable {d : ℕ}
namespace GlobalTheory.CompanionTheory.LocGrStep
theorem _root_.solution {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) {d : ℕ} (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
    (hc : E.GrConst Fil) (j q : ℕ) (r : ℤ) (hr : r = j + q) {ι : Type} [Fintype ι]
    (J : ι → Fin j → Fin d) (x : ι → Φ.A.obj E.D) (hx : ∀ i, x i ∈ (Fil q).S E.D) :
    ∃ c, Rep (Fil r) (Fil (r + 1)) (fun s => ∑ i, E.form σ (J i) (x i) s) c := by
  choose c hc' using fun i => GlobalTheory.CompanionTheory.CocProd.rep_form hF E σ hc j q r hr (J i) (x i) (hx i)
  exact ⟨_, rep_sum Finset.univ _ c fun i _ => hc' i⟩
end GlobalTheory.CompanionTheory.LocGrStep
