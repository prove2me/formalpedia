-- Prove2me | solution 1 for Formalism.L2.Th1.Top.InhA.joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:24:45.554914+00:00
-- url     : https://prove2.me/submissions/f3a1d66f-f32e-438e-8cc2-6d1d36dfa63a

import Definitions.hex_e1.hex_4b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementB
import Definitions.hex_63.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_UniformGaussModelCondition
import Definitions.hex_e8.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_SecondLevelOfNorm
import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_44.hex_fb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_RenameBlockSingleVariableSeries
import Theorems.hex_aa.hex_a9.Thm_Formalism_L2_Th1_Top_InhA_hyp_of_gram
import Theorems.hex_19.hex_8c.Thm_Formalism_L2_Th1_D_chainNonVacuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.InhA
open Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.Top.InhA
theorem _root_.solution (l : ℕ) [Fact l.Prime] (hl : 5 ≤ l) (ν r0 r1 : ℕ) [NeZero ν] :
    ∃ (σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l) (F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l)) (om oms : Fin ν → MaximalUnramifiedExtension l)
      (f f' : Fin ν × Fin r0 × Fin r1 → (Bool × Fin ν × Fin r0 × Fin r1) → MaximalUnramifiedExtension l),
      UnrOK (MaximalUnramifiedExtension l) l σ ∧ IsLawOfLog l F ∧ 2 ≤ 2 * ν ∧ Even (2 * ν) ∧ OwOK (2 * ν) σ om oms ∧
      TrDual (2 * ν) σ om oms ∧ (∃ ζ : MaximalUnramifiedExtension l, IsPrimitiveRoot ζ (l ^ (2 * ν) - 1)) ∧ IsHypPair σ f f' := by
  obtain ⟨σ, F, be, om, oms, U0, Φ, ph, hU, _, _, hζ2, hζ, h2, hev, _, hO, hT, hF, _⟩ :=
    chainNonVacuous l (by omega) ν r0 r1
  obtain ⟨f, f', hff⟩ := hyp_of_gram l σ hU hζ2 (Fin ν × Fin r0 × Fin r1)
  exact ⟨σ, F, om, oms, f, f', hU, hF, h2, hev, hO, hT, hζ, hff⟩
end Formalism.L2.Th1.Top.InhA
