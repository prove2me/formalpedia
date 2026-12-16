-- Prove2me | solution 1 for GlobalTheory.T.generalized_inverse_of_lift_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:02.372435+00:00
-- url     : https://prove2.me/submissions/177d26ee-0686-4cb7-bf69-e1ef40e74b32

import Mathlib
import Definitions.hex_e2.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocal
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_2f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftReductionZeroOfMaximalStatement
import Definitions.hex_da.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocalStatement
import Theorems.hex_85.hex_e8.Thm_GlobalTheory_CompanionTheory_PerfVB_exists_generalised_inverse_of_lift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A Q N : Type) [CommRing A] [IsLocalRing A] [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Free A Q] [AddCommGroup N] [Module A N] [Module.Finite A N] [Module.Free A N] (b : Q →ₗ[A] N), Lift b → ∃ s : N →ₗ[A] Q, b ∘ₗ s ∘ₗ b = b := by
  first | exact @GlobalTheory.CompanionTheory.PerfVB.exists_generalised_inverse_of_lift | exact GlobalTheory.CompanionTheory.PerfVB.exists_generalised_inverse_of_lift | (intros; apply GlobalTheory.CompanionTheory.PerfVB.exists_generalised_inverse_of_lift <;> assumption)
end _root_.GlobalTheory.T
