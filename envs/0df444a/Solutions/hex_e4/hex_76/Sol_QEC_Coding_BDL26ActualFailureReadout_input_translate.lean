-- Prove2me | solution 1 for QEC.Coding.BDL26ActualFailureReadout.input_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:34:20.571161+00:00
-- url     : https://prove2.me/submissions/919722fd-bec4-4559-84d7-fcf64d23c012

import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Definitions.hex_83.hex_d5.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryLogicalResidual
import Definitions.hex_99.hex_ef.Def_QEC_Coding_FiniteAlternatingConstruction_LocalizedHistoryErrorDescent
import Definitions.hex_87.hex_b5.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoLocalBranchEndpoint
import Definitions.hex_c7.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoOldXStarEndpoint
import Definitions.hex_41.hex_68.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_ActualFailureReadout

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ActualFailureReadout
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26HistoryErrorTelescoping BDL26HistoryLogicalResidual
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26LevelTwoCode BDL26LevelTwoDistance BDL26TannerLocalRegularity
open BDL26TransposedStoppedDecoder MultiscaleDecoder PauliSymplectic
open BDL26CSSHamiltonian
open scoped Classical BigOperators
namespace QEC.Coding.BDL26ActualFailureReadout
theorem _root_.solution (S : OddScale) (n : Nat) (u : XSyndromeDomain S n)
    (e : Word F (Physical S (n+2))) :
    perturbTop S n (input S n u) e=input S n (translateX S n u e) := by
  apply Subtype.ext
  change u.val+(indexedFamily S (n+2)).coboundary1 (TopIndex (n+2)) e=
    u.val+zSyndrome S (n+2) e
  rw [indexedFamily_coboundary1]
  rfl
end QEC.Coding.BDL26ActualFailureReadout
