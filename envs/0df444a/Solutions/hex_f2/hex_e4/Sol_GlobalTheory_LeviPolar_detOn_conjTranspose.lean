-- Prove2me | solution 1 for GlobalTheory.LeviPolar.detOn_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:52:42.920278+00:00
-- url     : https://prove2.me/submissions/87872a9f-dc1f-4180-b06c-416dbc5dc7a8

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
import Theorems.hex_77.hex_27.Thm_GlobalTheory_T_absDetOnStableSubspace_conjTranspose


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
namespace GlobalTheory.LeviPolar
theorem _root_.solution (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) (V : Submodule ℂ (Fin n → ℂ)) :
    (∀ y ∈ V, g *ᵥ y ∈ V) → (∀ y ∈ V, gᴴ *ᵥ y ∈ V) → GlobalTheory.FlagMeas.detOn gᴴ V = GlobalTheory.FlagMeas.detOn g V :=
  GlobalTheory.T.absDetOnStableSubspace_conjTranspose n g V
end GlobalTheory.LeviPolar
