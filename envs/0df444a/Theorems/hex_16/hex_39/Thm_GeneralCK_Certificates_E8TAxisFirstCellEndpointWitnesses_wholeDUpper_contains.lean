-- Prove2me | Theorems.hex_16.hex_39.Thm_GeneralCK_Certificates_E8TAxisFirstCellEndpointWitnesses_wholeDUpper_contains
-- name    : GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses.wholeDUpper_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-09-24T22:35:16.483669+00:00
-- url     : https://prove2.me/theorems/16395dce-5579-45b3-a4af-753b43aa837a
-- title:
--   E8 whole-cell D: checked upper endpoint enclosure
-- statement:
--   For the whole-cell D padded inverse bracket, let $a_0$ be its upper endpoint and let $J=[L/2^{160},U/2^{160}]$ be the saved endpoint output interval. Then $$Y(a_0)\in J.$$ Here $Y$ is the stable scalar slope map: with $z=e^{-2a}$, $r=(1-z)/(1+z)$, $q=4z/(1+z)^2$, $\ell=a+\log(1+z)$, and $h=\log(1+z)+2az/(1+z)$, $Y(a)=\frac{2}{\log 2}\left(a+\frac{rh}{q\ell}\right)$. The bracket and integer bounds L and U are the named exact constants in the formal statement. The enclosure is one of the two endpoint facts used to prove inverse-slope coverage by continuity.
-- source:
--   https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisFirstCellEndpointWitnesses.lean#L453-L458

import Definitions.hex_8e.hex_f4.Def_GeneralCK_E8_first_cell_inputs
import Definitions.hex_7f.hex_4f.Def_GeneralCK_E8_semantic_core
import Definitions.hex_4b.hex_05.Def_GeneralCK_E8TAxisFirstCellEndpointWitnesses_data

open GeneralCK GeneralCK.Certificates GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses
open Set GeneralCK.Certificates.DyadicInterval GeneralCK.Certificates.E8TAxisStableInterval GeneralCK.Certificates.E8TAxisStableScalar
open GeneralCK.Certificates.E8TAxisFirstCellInverseCoverage GeneralCK.Certificates.E8TAxisOneCellGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem GeneralCK.Certificates.E8TAxisFirstCellEndpointWitnesses.wholeDUpper_contains :
    wholeDUpperYBox.Contains (Y (upper E8TAxisFirstCellPaddedInputs.wholeDInput.alpha)) := by sorry
