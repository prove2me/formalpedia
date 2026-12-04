-- Prove2me | solution 1 for GlobalTheory.LeviPolar.mem_mats_leviOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:55:36.816769+00:00
-- url     : https://prove2.me/submissions/4e741d4e-aac4-4823-a4e6-9749499b515d

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_df.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceConjTransposeStatement
import Definitions.hex_de.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetOnStableSubspaceExpSmulStatement
import Definitions.hex_a1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomialStatement
import Definitions.hex_a8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryExistsSkewLogStatement
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExp
import Theorems.hex_39.hex_8a.Thm_Formalism_REAL_range_coeMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeviPolar
open Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.FlagLeviGroup
variable {n a : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.LeviPolar
theorem _root_.solution {W : Flag n a} {g : Matrix (Fin n) (Fin n) ℂ} :
    g ∈ mats (leviOne ε W) ↔ inUJ ε g ∧ (∀ i, ∀ y ∈ W i, g *ᵥ y ∈ W i ∧ gᴴ *ᵥ y ∈ W i) ∧
      ∀ i, detOn g (W i) = 1 := by
  constructor
  · rintro ⟨u, ⟨hM, hD⟩, rfl⟩
    exact ⟨u.2, hM, hD⟩
  · rintro ⟨hU, hM, hD⟩
    obtain ⟨u, rfl⟩ : g ∈ Set.range (coeMatrixAlt ε) := by rw [range_coeMatrix]; exact hU
    exact ⟨u, ⟨hM, hD⟩, rfl⟩
end GlobalTheory.LeviPolar
