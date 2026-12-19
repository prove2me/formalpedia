-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.HTCoUniq.smul_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:53:52.841387+00:00
-- url     : https://prove2.me/submissions/5cd5315c-0115-41e4-a0c1-664b3f9d9d37

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsEqSubOfMemCob
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrimeStatement
import Definitions.hex_5e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TateDiscreteInertiaKummerCoboundaryBoundStatement
import Definitions.hex_a7.hex_cb.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ExistsApplyEqOfMemDec
import Definitions.hex_95.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqTrue
import Theorems.hex_b6.hex_de.Thm_GlobalTheory_LambdaValuationPowers_HTCoUniq_mem_ball
import Theorems.hex_a9.hex_03.Thm_Formalism_ELL_VeluIntegrality_mem_ball
import Theorems.hex_8e.hex_9a.Thm_Formalism_L2_Th1_E_CompatibleChartOperations_mem_ball
import Theorems.hex_3c.hex_9c.Thm_Formalism_L2_Th1_E_Shape_mem_ball
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a0.hex_50.Thm_P2M_Formalism_BasicNotions_Examples__LB_mem_ball_a4fbc7617a44


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers GlobalTheory.LambdaValuationPowers.HTCoUniq
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {Γ : Type} [Group Γ] [MulSemiringAction Γ K]
namespace GlobalTheory.LambdaValuationPowers.HTCoUniq
theorem _root_.solution (hn : ∀ (g : Γ) (x : K), ‖g • x‖ = ‖x‖) (g : Γ) {π z : K} (hz : z ∈ ball π) : g • z ∈ ball π := by
  rw [mem_ball, hn]; exact hz
end GlobalTheory.LambdaValuationPowers.HTCoUniq
