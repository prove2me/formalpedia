-- Prove2me | Theorems.hex_2d.hex_35.Thm_GlobalTheory_CompanionTheory_LocGrStep_delta_form
-- name    : GlobalTheory.CompanionTheory.LocGrStep.delta_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:35:08.537538+00:00
-- url     : https://prove2.me/theorems/2d35363d-972d-5d46-b7c1-afdc4da487d9
-- title:
--   Loc Gr Step: delta form
-- statement:
--   The Loc Gr Step construction uses the delta form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L119-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalGradedVanishing.lean#L119-L157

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
universe w in

theorem GlobalTheory.CompanionTheory.LocGrStep.delta_form (Q : Poly Φ) {Fil : ℤ → IdF Φ.A} (hF : IsFil Φ Fil) (E : Frame Φ (d + 1)) (σ : ∀ T : C, E.D ⟶ T)
    (hc : E.GrConst Fil) {r : ℤ} (k q : ℕ) (hr : r = k + 1 + q) (I : Fin k → Fin d) (x : Φ.A.obj E.D)
    (hx : x ∈ (Fil q).S E.D)
    (β : Cut.P0 Q ⋙ Cut.U E ⋙ gr Fil r ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ gr Fil (r - 1))
    (hform : ∀ (X : Pt E) (c c' : ℕ →₀ Φ.A.obj X.T) (z : sqM (Fil r) (Fil (r + 1)) (Q.P X.T))
      (z' : sqM (Fil (r - 1)) (Fil (r - 1 + 1)) (Q.P X.T)), (∀ k, c' k = c (k + 1)) →
      z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
      z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
      (β.app X).hom z = z')
    (δ : ∀ n, (CH.cx (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil (r - 1))).H n →ₗ[R] (CH.cx (gr Fil r)).H (n + 1))
    (hδ : ∀ (n : ℕ) (y : (CH.cx (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil r)).X n) (x : (CH.cx (gr Fil r)).X (n + 1))
      (hz : (CH.cx (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil (r - 1))).d n
        ((CH.Mor.ofNatTrans (Functor.whiskerLeft (Pt.Sσ σ) β)).hom.f n y) = 0)
      (hx : (CH.cx (gr Fil r)).d (n + 1) x = 0),
      (CH.Mor.ofNatTrans (alpha Q Fil σ r)).hom.f (n + 1) x = (CH.cx (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil r)).d n y →
      δ n ((CH.cx (Cut.Pσ Q σ ⋙ Cut.U E ⋙ gr Fil (r - 1))).cls
        ((CH.Mor.ofNatTrans (Functor.whiskerLeft (Pt.Sσ σ) β)).hom.f n y) hz) = (CH.cx (gr Fil r)).cls x hx)
    (a : CH.H (gr (Fl Fil E) (r - 1)) k) (w : CH.H (gr Fil r) (k + 1))
    (ha : Rep (Fl Fil E (r - 1)) (Fl Fil E (r - 1 + 1)) ((Cut.E1 E).form Cut.can I x) a)
    (hw : Rep (Fil r) (Fil (r + 1)) (E.form σ (Fin.cons 0 (Fin.succ ∘ I)) x) w) :
    δ k (rho Q Fil σ (r - 1) k a) = -w := by sorry
