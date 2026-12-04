-- Prove2me | Theorems.hex_41.hex_bc.Thm_GlobalTheory_CompanionTheory_LocGrStep_lift_form
-- name    : GlobalTheory.CompanionTheory.LocGrStep.lift_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:35:12.140206+00:00
-- url     : https://prove2.me/theorems/41bcdc59-db02-5f9f-a60d-ea806d9e6ca5
-- title:
--   Loc Gr Step: lift form
-- statement:
--   The Loc Gr Step construction uses the lift form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L85-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L85-L117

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
universe w in

theorem GlobalTheory.CompanionTheory.LocGrStep.lift_form (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T)
    {r : ℤ} (k q : ℕ) (hr : r = k + 1 + q) (I : Fin k → Fin d) (x : Φ.A.obj E.D) (hx : x ∈ (Fil q).S E.D)
    (β : Cut.P0 Q ⋙ Cut.U E ⋙ gr Fil r ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ gr Fil (r - 1))
    (hform : ∀ (X : Pt E) (c c' : ℕ →₀ Φ.A.obj X.T) (z : sqM (Fil r) (Fil (r + 1)) (Q.P X.T))
      (z' : sqM (Fil (r - 1)) (Fil (r - 1 + 1)) (Q.P X.T)), (∀ k, c' k = c (k + 1)) →
      z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
      z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
      (β.app X).hom z = z')
    (g : CH.Cn (gr Fil (r - 1)) k)
    (hg : ∀ s, (show sqM _ _ _ from g s).1 = Ideal.Quotient.mk _ (E.form σ (Fin.succ ∘ I) x s)) :
    ∃ y : CH.Cn (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil r) k,
      (∀ s, (show sqM _ _ _ from y s).1 = Ideal.Quotient.mk _
        ((Q.X (s.obj (Fin.last k)) + (Φ.A.map (Q.j _)).hom (E.a σ 0 (s.map (homOfLE (Fin.zero_le (Fin.last k)))))) *
          (Φ.A.map (Q.j _)).hom (E.form σ (Fin.succ ∘ I) x s))) ∧
      (CH.Mor.ofNatTrans (Functor.whiskerLeft (Pt.Sσ σ) β)).pullC k y =
        (CH.Mor.ofNatTrans (alpha Q Fil σ (r - 1))).pullC k g := by sorry
