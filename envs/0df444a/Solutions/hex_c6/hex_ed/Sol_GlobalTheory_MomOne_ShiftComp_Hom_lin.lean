-- Prove2me | solution 1 for GlobalTheory.MomOne.ShiftComp.Hom.lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:31:08.125438+00:00
-- url     : https://prove2.me/submissions/be39a2d3-312d-4400-b22b-78076edcee69

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
import Theorems.hex_41.hex_7c.Thm_GlobalTheory_MomOne_ShiftComp_bd_X
import Theorems.hex_d8.hex_94.Thm_GlobalTheory_MomOne_ShiftComp_bdd_C
import Theorems.hex_ce.hex_e2.Thm_GlobalTheory_MomOne_ShiftComp_bdd_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ShiftComp
namespace Hom
theorem _root_.solution {Φ : ℂ_[q]⟦X⟧ → ℂ_[q]⟦X⟧} (h : Hom Φ) (c : ℂ_[q]) :
    Φ (C c * (1 + X) - 1) = C c * (1 + Φ X) - 1 := by
  have b1 : Bdd (X : ℂ_[q]⟦X⟧) := ⟨1, bd_X⟩
  have e : (C c * (1 + X) - 1 : ℂ_[q]⟦X⟧) = C c * X + C (c - 1) := by rw [map_sub, map_one]; ring
  rw [e, h.add _ _ (bdd_mul (bdd_C _) b1) (bdd_C _), h.mul _ _ (bdd_C _) b1, h.const, h.const, map_sub, map_one]
  ring
end Hom
end GlobalTheory.MomOne.ShiftComp
