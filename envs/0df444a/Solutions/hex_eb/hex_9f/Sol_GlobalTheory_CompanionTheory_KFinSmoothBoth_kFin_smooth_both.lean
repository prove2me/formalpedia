-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFinSmoothBoth.kFin_smooth_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:45:40.495254+00:00
-- url     : https://prove2.me/submissions/bb7ad4f0-af58-47ab-94b2-f4f53ce7519d

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_f7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerived
import Definitions.hex_8e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVecUnitaryModule
import Definitions.hex_c2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KFiniteVectorsIrreducibleUnitaryUnitaryGroupPQ
import Definitions.hex_3e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KFinSmoothBoth
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_97.hex_2f.Thm_GlobalTheory_CompanionTheory_Published_kFiniteVectors_irreducibleUnitary_unitaryGroupPQ
import Theorems.hex_50.hex_b3.Thm_GlobalTheory_Published_AnalyticOnUJ_smoothOnH
import Theorems.hex_3a.hex_92.Thm_GlobalTheory_Published_AnalyticOnUJ_smoothVec
import Theorems.hex_61.hex_26.Thm_GlobalTheory_Published_HarishChandraModules_smoothOnH
import Theorems.hex_c5.hex_f7.Thm_GlobalTheory_Published_HarishChandraModules_smoothVec
import Theorems.hex_38.hex_e9.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_smoothOnH
import Theorems.hex_1d.hex_4e.Thm_GlobalTheory_Published_KFiniteVectorsUnitary_smoothVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFinSmoothBoth
namespace GlobalTheory.CompanionTheory.KFinSmoothBoth
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ) (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.QuantumDeterminants.IsHCParam lam →
    Formalism.MainNotions.S.IsDS ε lam σ → ∀ v : H, Formalism.MainNotions.S.IsKFin ε σ v →
    v ∈ GlobalTheory.SmoothVecMod.smoothVec ε σ ∧ v ∈ PI.PhMeasCore.smoothVecs (Formalism.REAL.Jm ε) σ := by
  intro n ε lam H _ _ σ _ hσ v hv
  have := hσ.1
  have h : Formalism.QuantumDeterminants.SmoothOnH (Formalism.REAL.Jm ε) fun g => σ g v :=
    GlobalTheory.Published.KFiniteVectorsUnitary.smoothOnH GlobalTheory.CompanionTheory.Published.kFiniteVectors_irreducibleUnitary_unitaryGroupPQ
      hσ.2.2.1 hσ.2.2.2.1 hv
  exact ⟨h, h⟩
end GlobalTheory.CompanionTheory.KFinSmoothBoth
