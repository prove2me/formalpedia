-- Prove2me | solution 1 for GlobalTheory.RhoLowProof.twist_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:20.747888+00:00
-- url     : https://prove2.me/submissions/12e07108-a3e7-44db-b47e-d72856c28bb9

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactors
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_f5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValuationGeOfIntegralAtPrimeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaValuesAtNegIntUniqueStatement
import Definitions.hex_58.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuTwistedTupleIsCMValueHeckeCharacterStatement
import Definitions.hex_dc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlacesUnderSplitCoprimeConductorStatement
import Definitions.hex_32.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareNuTwistedTupleRamifiedAtTwistPlaceStatement
import Definitions.hex_7d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistPlacesUnderPrimeNotMemOfNormCoprimeStatement
import Definitions.hex_91.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LValueRatioLowerBoundGauge
import Theorems.hex_01.hex_58.Thm_GlobalTheory_T_twist_places_under_prime_not_mem_of_norm_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.CMVal
open Formalism.DivisionValues (vw)
open GlobalTheory GlobalTheory.RhoLowProof
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc)
open Classical
namespace GlobalTheory.RhoLowProof
theorem _root_.solution (t : T) {l : ℕ} (hl : l.Prime) {w : Formalism.PairingDivisionLocalBalance.Pl D.what₂.LL} (hlw : (l : 𝓞 D.what₂.LL) ∈ w.asIdeal)
    (hQ : (GlobalTheory.SqTop.Qn G t : 𝓞 D.what₂.LL) ∉ w.asIdeal) :
    ∀ q ∈ (GlobalTheory.SqTop.twPl G t).image (fun P => P.under (𝓞 D.host.F)), (l : 𝓞 D.host.F) ∉ q.asIdeal :=
  GlobalTheory.T.twist_places_under_prime_not_mem_of_norm_coprime G t hl hlw hQ
end GlobalTheory.RhoLowProof
