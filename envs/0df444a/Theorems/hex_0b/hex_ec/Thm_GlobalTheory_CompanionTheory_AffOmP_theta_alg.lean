-- Prove2me | Theorems.hex_0b.hex_ec.Thm_GlobalTheory_CompanionTheory_AffOmP_theta_alg
-- name    : GlobalTheory.CompanionTheory.AffOmP.theta_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:36.540254+00:00
-- url     : https://prove2.me/theorems/0bec7b80-2130-5052-8c89-35c5c2eefcbc
-- title:
--   Aff Om P: theta alg
-- statement:
--   The Aff Om P construction uses the theta alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineFormsOfFormUniqueness.lean#L462-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AffineFormsOfFormUniqueness.lean#L462-L487

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormFrame
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_2a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormVanishOfFrame
import Definitions.hex_a8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedVanishing
import Definitions.hex_3a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolynomialTransfer
import Definitions.hex_35.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineFormsOfFormUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffOmP
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
open GlobalTheory.CompanionTheory.GrForm

theorem GlobalTheory.CompanionTheory.AffOmP.theta_alg {V : Z.Opens} {s d : ℕ} (E : Frame (sP (SS q 1 s V)) d) (σ : ∀ T, E.D ⟶ T)
    (θ : Γ(Z, V) ≃+* (sP (SS q 1 s V)).A.obj E.D) (hGr : E.GrConst (sFil (SS q 1 s V)))
    (hbot : (sFil (SS q 1 s V) 1).S E.D = ⊥)
    (hpt : ∀ (T : (SS q 1 s V).FullSubcategory) (h : InU V T.obj) (f : Γ(Z, V)),
        Ideal.Quotient.mk T.obj.J (show T.obj.B from ((sP (SS q 1 s V)).A.map (σ T)).hom (θ f)) = ev T.obj h f) :
    ∃ θ' : Sec q V ≃ₐ[K] (sP (SS q 1 s V)).A.obj E.D, ∀ f : Γ(Z, V), θ' f = θ f := by sorry
