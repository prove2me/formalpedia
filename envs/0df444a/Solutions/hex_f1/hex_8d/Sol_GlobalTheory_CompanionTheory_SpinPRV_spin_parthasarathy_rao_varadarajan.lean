-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SpinPRV.spin_parthasarathy_rao_varadarajan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:46:36.127408+00:00
-- url     : https://prove2.me/submissions/4cc76d65-2a32-4887-aa2a-c5a622380a51

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStable
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVectorStatement
import Definitions.hex_cf.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeightStatement
import Definitions.hex_e8.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinGlRelationsAdjointStatement
import Definitions.hex_7b.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightModuleStatement
import Definitions.hex_e8.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sl2SquareKillsVectorStatement
import Definitions.hex_35.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpinTensorHighestWeightStatement
import Definitions.hex_78.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents
import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_52.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajan
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_SpinPRV_assemble
import Theorems.hex_0b.hex_cc.Thm_GlobalTheory_T_clifford_vector_spin_weight
import Theorems.hex_e8.hex_31.Thm_GlobalTheory_T_exists_clifford_lowest_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SpinPRV
namespace GlobalTheory.CompanionTheory.SpinPRV
theorem _root_.solution : ∀ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (c : Fin n → Fin n → Matrix ι ι ℂ), IsCliff c ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (Kf : Fin n → Fin n → Module.End ℂ V)
      (S : Submodule ℂ V) (ν : Fin n → ℤ) (v : V), Formalism.REAL.GlRel Kf →
      (∀ a b (x y : V), ⟪Kf a b x, y⟫_ℂ = ⟪x, Kf b a y⟫_ℂ) → FiniteDimensional ℂ S → (∀ a b, ∀ w ∈ S, Kf a b w ∈ S) →
      v ∈ S → v ≠ 0 → Formalism.REAL.KHighest (fun _ => true) Kf (wtR ν) v →
      ∃ w : Equiv.Perm (Fin n), Antitone (fun a => wtR ν (w a) - rhoV n (w a)) ∧ ∃ x : ι → V, x ≠ 0 ∧
        Formalism.REAL.KHighest (fun _ => true) (yF Kf c) (fun a => wtR ν (w a) - rhoV n (w a)) x := by
  intro n
  obtain ⟨ι, hF, hD, c, hc, q, hq0, hq⟩ := GlobalTheory.T.exists_clifford_lowest_vector n
  letI := hF
  letI := hD
  obtain ⟨h1, h2⟩ := GlobalTheory.T.clifford_vector_spin_weight c hc q hq
  refine ⟨ι, hF, hD, c, hc, ?_⟩
  intro V _ _ Kf S ν v hK hKu hfd hst hvS hv0 hv
  exact assemble c hc q hq0 h1 h2 V Kf S ν v hK hKu hfd hst hvS hv0 hv
end GlobalTheory.CompanionTheory.SpinPRV
