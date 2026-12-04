-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffOmP.exists_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:32:09.945153+00:00
-- url     : https://prove2.me/submissions/9c96664e-2bae-4a8d-8904-8041a9882bcc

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
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_b7.hex_80.Thm_GlobalTheory_CompanionTheory_GrForm_lft_spec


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
namespace GlobalTheory.CompanionTheory.AffOmP
theorem _root_.solution {V : Z.Opens} {s d : ℕ} (hle : SS q 1 s V ≤ inU q V) (E : Frame (sP (SS q 1 s V)) d) (σ : ∀ T, E.D ⟶ T)
    (θ : Sec q V → (sP (SS q 1 s V)).A.obj E.D)
    (hpt : ∀ (T : (SS q 1 s V).FullSubcategory) (h : InU V T.obj) (f : Γ(Z, V)),
        Ideal.Quotient.mk T.obj.J (show T.obj.B from ((sP (SS q 1 s V)).A.map (σ T)).hom (θ f)) = ev T.obj h f) :
    ∃ Λ : Lifts q V, ∀ {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) (x : ComposableArrows (SS q 1 s V).FullSubcategory a),
      Λ.form g₀ g (x ⋙ ObjectProperty.ιOfLE hle) = liftF E σ θ g₀ g x := by
  classical
  let v : ∀ T : (inU q V).FullSubcategory, Sec q V → T.obj.B := fun T g =>
    if hT : SS q 1 s V T.obj then ((sP (SS q 1 s V)).A.map (σ ⟨T.obj, hT⟩)).hom (θ g) else lft V T.obj g
  have hvP : ∀ (T : (SS q 1 s V).FullSubcategory) (g : Sec q V),
      v ⟨T.obj, hle _ T.property⟩ g = ((sP (SS q 1 s V)).A.map (σ T)).hom (θ g) := fun T g => dif_pos T.property
  refine ⟨⟨v, fun T g => ?_⟩, fun {a} g₀ g x => ?_⟩
  · by_cases hT : SS q 1 s V T.obj
    · have e : v T g = ((sP (SS q 1 s V)).A.map (σ ⟨T.obj, hT⟩)).hom (θ g) := dif_pos hT
      rw [e]
      exact hpt ⟨T.obj, hT⟩ T.property g
    · have e : v T g = lft V T.obj g := dif_neg hT
      rw [e]
      exact lft_spec _ T.property g
  · unfold Lifts.form liftF
    refine congrArg₂ (· * ·) (hvP _ g₀) (Finset.prod_congr rfl fun k _ => ?_)
    have e1 := hvP (x.obj k.succ) (g k)
    have e2 := hvP (x.obj k.castSucc) (g k)
    change (x.map _).hom.φ (v ⟨_, _⟩ (g k)) - (x.map _).hom.φ (v ⟨_, _⟩ (g k)) = _
    rw [e1, e2]
    rfl
end GlobalTheory.CompanionTheory.AffOmP
