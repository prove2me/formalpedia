-- Prove2me | Theorems.hex_17.hex_3b.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_pull
-- name    : GlobalTheory.CompanionTheory.LocGrStep.sum_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:09:33.526612+00:00
-- url     : https://prove2.me/theorems/173bc2ca-180f-5232-a3e0-0e4ce9f69ff8
-- title:
--   Loc Gr Step: sum pull
-- statement:
--   The Loc Gr Step construction uses the sum pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L240-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L240-L251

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
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1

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
variable {Fil : ℤ → IdF Φ.A} {E : Frame Φ (d + 1)} {σ : ∀ T : C, E.D ⟶ T} {r : ℤ}
  {π : ∀ n, CH.H (gr Fil r) n →ₗ[R] CH.H (gr (Fl Fil E) r) n}
  {ε : ∀ n, CH.H (gr (Fl Fil E) (r - 1)) n →ₗ[R] CH.H (gr Fil r) (n + 1)}
  {θ : ∀ n, CH.H (gr (Fl Fil E) r) n →ₗ[R] CH.H (gr (Fl Fil E) (r - 1)) n}

theorem GlobalTheory.CompanionTheory.LocGrStep.sum_pull (hF : IsFil Φ Fil) (hc : E.GrConst Fil) (P : Pack Fil E σ r π ε θ) {j q : ℕ} (hr : r = j + q)
    (x : Idx j d → Φ.A.obj E.D) (hx : ∀ I, x I ∈ (Fil q).S E.D) (a : CH.H (gr (Fl Fil E) r) j) (b : CH.H (gr Fil r) j)
    (ha : Rep (Fl Fil E r) (Fl Fil E (r + 1)) (fun s => ∑ I : Idx j d, (Cut.E1 E).form Cut.can I.1 (x I) s) a)
    (hb : Rep (Fil r) (Fil (r + 1)) (fun s => ∑ I : Idx j d, E.form σ (Fin.succ ∘ I.1) (x I) s) b) : π j b = a := by sorry
