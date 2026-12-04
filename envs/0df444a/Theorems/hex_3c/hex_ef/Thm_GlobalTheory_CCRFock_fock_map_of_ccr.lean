-- Prove2me | Theorems.hex_3c.hex_ef.Thm_GlobalTheory_CCRFock_fock_map_of_ccr
-- name    : GlobalTheory.CCRFock.fock_map_of_ccr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:13:25.316537+00:00
-- url     : https://prove2.me/theorems/3cef2396-9586-5dcd-98c6-72e1df74d5f6
-- title:
--   CCRFock: fock map of ccr
-- statement:
--   The CCRFock construction uses the fock map of ccr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockMapOfCanonicalCommutationRelations.lean#L49-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockMapOfCanonicalCommutationRelations.lean#L49-L108

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
import Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingOperatorsPolynomialEvalPderivStatement
import Definitions.hex_2e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfMapPderivEqAndMapOneNeZeroStatement
import Definitions.hex_34.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesInjectiveStatement
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesCompMulLeftXStatement
import Definitions.hex_31.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPolynomialsToProductVariablesCompPderivStatement
import Definitions.hex_23.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCreationOperatorsCommuteOfCcrStatement
import Definitions.hex_99.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergAnnihilationCreationCommutatorEqDeltaStatement
import Definitions.hex_f8.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFamilyExpandCreationAnnihilationStatement
import Definitions.hex_53.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsEqSumMulLeftPderivStatement
import Definitions.hex_02.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapOfCanonicalCommutationRelations
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
noncomputable section
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial

theorem GlobalTheory.CCRFock.fock_map_of_ccr : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {W : Type} [Fintype W] [DecidableEq W] {P Q R S : ℕ}
    (H : (W → Matrix (Ix P Q) (Ix R S) ℂ) → Module.End ℂ V),
    (∀ c c', H (c + c') = H c + H c') → (∀ (r : ℝ) c, H ((r : ℂ) • c) = (r : ℂ) • H c) →
    (∀ c c', H c * H c' - H c' * H c =
      ((4 * Real.pi : ℂ) * Complex.I * ((∑ w, ∑ a, ∑ b, lineSign a b * c w a b * star (c' w a b)).im : ℂ)) • 1) →
    ∀ f₀ : V, f₀ ≠ 0 →
    (∀ w a b, H (Pi.single w (Matrix.single a b 1)) f₀ +
      (lineSign a b * Complex.I) • H (Pi.single w (Matrix.single a b Complex.I)) f₀ = 0) →
    ∃ Φ : (⨂[ℂ] _ : W, Pol P Q R S) →ₗ[ℂ] V, Function.Injective Φ ∧
      ∀ c T, Φ (sumPl (fun w => heisOp (c w)) T) = H c (Φ T) := by sorry
