-- Prove2me | solution 1 for GlobalTheory.Survey.SlowDecayFunctions.not_twistJumps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:31.058453+00:00
-- url     : https://prove2.me/submissions/09ae337b-d824-4257-ab93-f0fa0460c874

import Mathlib
import Definitions.hex_bc.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DualExactSequence
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_84.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalKsOfFinExt
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b3.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRealPD
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Theorems.hex_6c.hex_1c.Thm_GlobalTheory_Survey_SlowDecayFunctions_not_jump_neg_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.SlowDecayFunctions
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.DualExactSequence
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Survey.SlowDecayFunctions
theorem _root_.solution (P : LocPrime l) {K LL : FinExt l} {s : ℕ} (h : Good K s LL) (T T' : Lat K LL)
    (e : IsTwistRep (cycLL (P.PD K) ↥LL.1) T.ρ T'.ρ) (hT : IsDR (P.PD K) T.ρ) (τ : Emb K LL)
    (h0 : IsJumpV (P.PD K) T.ρ τ 0) : ¬ TwistJumps l (slowly P) := fun H =>
  not_jump_neg_one P T' τ (((H K s LL h T T' e hT).2 τ 0).1.2 h0)
end GlobalTheory.Survey.SlowDecayFunctions
