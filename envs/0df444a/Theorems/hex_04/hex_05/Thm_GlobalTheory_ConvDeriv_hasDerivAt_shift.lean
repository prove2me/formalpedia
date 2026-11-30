-- Prove2me | Theorems.hex_04.hex_05.Thm_GlobalTheory_ConvDeriv_hasDerivAt_shift
-- name    : GlobalTheory.ConvDeriv.hasDerivAt_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:13.555331+00:00
-- url     : https://prove2.me/theorems/04051d8f-6cc7-5d08-b0a9-74fdd37db633
-- title:
--   Conv Deriv: has Deriv At shift
-- statement:
--   The Conv Deriv construction uses the has Deriv At shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L28-L42

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ConvDeriv.hasDerivAt_shift {c : ℝ → G} (ha : ∀ a b, c (a + b) = c a * c b) {ψ ψ' : G → ℂ}
    (hd : ∀ y, HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' y) 0) (y : G) (s : ℝ) :
    HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' ((c s)⁻¹ * y)) s := by sorry
