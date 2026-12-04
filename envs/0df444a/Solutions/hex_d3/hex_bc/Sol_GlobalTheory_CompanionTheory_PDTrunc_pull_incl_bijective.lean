-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.pull_incl_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:10:58.79294+00:00
-- url     : https://prove2.me/submissions/8a95bacf-767b-4d2c-b983-b8b725676571

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_08.hex_3e.Thm_GlobalTheory_CompanionTheory_PDTrunc_pull_bij_of_adj
import Theorems.hex_db.hex_25.Thm_GlobalTheory_CompanionTheory_PDTrunc_H_subsingleton
import Theorems.hex_78.hex_ff.Thm_GlobalTheory_CompanionTheory_PDTrunc_q_bot
import Theorems.hex_7e.hex_d4.Thm_GlobalTheory_CompanionTheory_PDTrunc_inU_q
import Theorems.hex_00.hex_01.Thm_GlobalTheory_CompanionTheory_PDTrunc_q_tf
import Theorems.hex_55.hex_50.Thm_GlobalTheory_CompanionTheory_PDTrunc_unit_bij
import Theorems.hex_c5.hex_37.Thm_GlobalTheory_CompanionTheory_PDTrunc_sq_sub
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution : ∀ {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} (Q₀ : ObjectProperty (Thick (nlFun γ 0 X q κ))) (l s : ℕ)
    (hQ : (Q₀ = ⊤ ∧ l = 1) ∨ ∃ s', s ≤ s' ∧ Q₀ = TF l s') (𝒱 : Set X.Opens) (h : St (TF l s) 𝒱 ≤ St Q₀ 𝒱) (r r' : ℤ) (hr : r' ≤ s) (j : ℕ),
    Function.Bijective (((incl h).sq (incl_fil h r) (incl_fil h r')).pull j) := by
  intro O R _ _ I γ X q κ Q₀ l s hQ 𝒱 h r r' hr j
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hr0 : r' ≤ 0 := by exact_mod_cast hr
    have h1 := H_subsingleton (sq_sub (St Q₀ 𝒱) r r' hr0) j
    have h2 := H_subsingleton (sq_sub (St (γ := γ) (p := 0) (q := q) (κ := κ) (TF l 0) 𝒱) r r' hr0) j
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · have hq : ∀ T, St Q₀ 𝒱 T → St (TF l s) 𝒱 (qT T hs) := by
      rintro T ⟨hT, V, hV, hU⟩
      refine ⟨⟨q_bot T hs, q_tf T hs ?_⟩, V, hV, inU_q hU hs⟩
      rcases hQ with ⟨-, rfl⟩ | ⟨s', -, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr hT.2
    have h0 : ∀ T : Thick (nlFun γ 0 X q κ), St (TF l s) 𝒱 T → T.pdPow s = ⊥ := fun T hT => hT.1.1
    exact pull_bij_of_adj ((incl h).sq (incl_fil h r) (incl_fil h r')) (trunc hs hq) (truncAdj hs hq h h0)
      (unit_bij hs hq h h0 r r' hr) j
end GlobalTheory.CompanionTheory.PDTrunc
