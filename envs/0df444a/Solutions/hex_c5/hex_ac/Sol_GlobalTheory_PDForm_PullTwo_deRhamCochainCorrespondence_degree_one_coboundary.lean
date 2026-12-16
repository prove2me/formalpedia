-- Prove2me | solution 1 for GlobalTheory.PDForm.PullTwo.deRhamCochainCorrespondence_degree_one_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:16:42.352331+00:00
-- url     : https://prove2.me/submissions/d3416412-14f4-4c98-98b6-a02628badc14

import Mathlib
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFormsBijectiveDegreeOneTwoStatement
import Definitions.hex_bb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeTwoClassPullbackOfCoboundary
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_PDForm_PullTwo_pairFirstOpenFunctionSections_natural
import Theorems.hex_69.hex_de.Thm_GlobalTheory_PDForm_PullTwo_pairFirstOpenOneForms_natural
import Theorems.hex_7d.hex_7e.Thm_GlobalTheory_PDForm_PullTwo_pairFirstOpenOneForms_kaehler_differential
import Theorems.hex_c6.hex_aa.Thm_GlobalTheory_PDForm_PullTwo_pairFirstOpenTwoForms_exterior_derivative
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.PullTwo
variable {D D' : Data} (Λ' : Lift D') (φ : D'.X ⟶ D.X)
variable {φ}
namespace GlobalTheory.PDForm.PullTwo
theorem _root_.solution {g : (Kp Λ' φ).T1} {c : Tot1 (OPair φ D'.s)} (hf : ∀ p q a, i0 Λ' φ q (c.1 p q a) = g.1 p q a)
    (hω : ∀ p, i1 Λ' φ p (c.2 p) = g.2 p) : Cor Λ' ((Kp Λ' φ).D1 g) (dTot1 _ c) := by
  unfold Cor
  refine ⟨fun p q r a b ↦ ?_, fun p q a ↦ ?_, fun p ↦ ?_⟩
  · rw [cechDeRhamTotalDifferentialOne_functionPart, map_add, map_sub, pairFirstOpenFunctionSections_natural, hf, hf, hf]
    all_goals rfl
  · rw [dTot1_a, map_sub, map_sub, hω, pairFirstOpenOneForms_natural, hω, pairFirstOpenOneForms_kaehler_differential, hf]
    all_goals rfl
  · rw [dTot1_η, pairFirstOpenTwoForms_exterior_derivative, hω]
    all_goals rfl
end GlobalTheory.PDForm.PullTwo
