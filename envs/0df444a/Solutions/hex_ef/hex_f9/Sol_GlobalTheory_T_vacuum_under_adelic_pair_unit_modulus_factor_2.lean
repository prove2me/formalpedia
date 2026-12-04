-- Prove2me | solution 2 for GlobalTheory.T.vacuum_under_adelic_pair_unit_modulus_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:31:40.995702+00:00
-- url     : https://prove2.me/submissions/403c0e97-0642-4142-bbd7-4fa8b0ba0acc

import Mathlib
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairUnitModulusFactor
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairUnitModulusFactorStatement
import Theorems.hex_cc.hex_fe.Thm_GlobalTheory_ArchFree_weilc_vacuum_under_adelic_pair
import Theorems.hex_4f.hex_a4.Thm_GlobalTheory_NormSum_vacuum_under_adelic_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), Crv D cc δ → ∀ (N N' : ℕ), Even (N * N') → ∀ e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N'), ∀ (W : WeilO D cc δ N N' e0) (g : GA D N) (g' : GA D N') L₁ L₁', Moves D (g : GL (Fin N) (AE D)) L₁ → Moves D (g' : GL (Fin N') (AE D)) L₁' → ∃ c : ℂ, Mod1All c ∧ (W.Om g g' e0 = fun z => c * Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L₁ L₁') e0 z) ∧ ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (k' : GA D N'), k' ∈ intG D N' → TrivAt D p (g : GL (Fin N) (AE D)) → TrivAt D p ((g' * k' : GA D N') : GL (Fin N') (AE D)) → ‖lamC lam c‖ = 1 := by
  first | exact @GlobalTheory.ArchFree.weilc.vacuum_under_adelic_pair | exact GlobalTheory.ArchFree.weilc.vacuum_under_adelic_pair | (intros; apply GlobalTheory.ArchFree.weilc.vacuum_under_adelic_pair <;> assumption)
end _root_.GlobalTheory.T
