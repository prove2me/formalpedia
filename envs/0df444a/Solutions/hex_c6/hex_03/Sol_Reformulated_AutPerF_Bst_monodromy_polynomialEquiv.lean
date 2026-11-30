-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.monodromy_polynomialEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:14:19.204371+00:00
-- url     : https://prove2.me/submissions/075c8eee-3c1d-4701-866a-0f805a417649

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_1a.hex_2a.Thm_Reformulated_AutPerF_Bst_monodromy_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
open Reformulated.AutPerF.Bst
open Polynomial
variable [IsDomain R] [CharZero R] [ValuationRing R]
namespace Reformulated.AutPerF.Bst
theorem _root_.solution (ϖ : PFlat p R) (f : (Bcris p R)[X]) :
    monodromy p R (polynomialEquiv ϖ f) = -polynomialEquiv ϖ (derivative f) :=
  monodromy_aeval ϖ f
end Reformulated.AutPerF.Bst
