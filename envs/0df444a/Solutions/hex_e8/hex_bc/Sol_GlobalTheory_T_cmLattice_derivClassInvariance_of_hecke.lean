-- Prove2me | solution 1 for GlobalTheory.T.cmLattice_derivClassInvariance_of_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:22:11.356068+00:00
-- url     : https://prove2.me/submissions/3875c0d3-9109-4355-98ae-ca67ac060868

import Mathlib
import Definitions.hex_30.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDerivClassInvarianceOfHecke
import Definitions.hex_b4.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DefiningCoordinates
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeDerivClassInvarianceOfHeckeStatement
import Theorems.hex_b7.hex_67.Thm_GlobalTheory_DerivAtOrigin_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.HeckeWeightTwo → GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates.Statement := by
  first | exact @GlobalTheory.DerivAtOrigin.statement | exact GlobalTheory.DerivAtOrigin.statement | (intros; apply GlobalTheory.DerivAtOrigin.statement <;> assumption)
end _root_.GlobalTheory.T
