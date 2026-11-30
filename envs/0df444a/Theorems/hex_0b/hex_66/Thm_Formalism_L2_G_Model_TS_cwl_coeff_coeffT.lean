-- Prove2me | Theorems.hex_0b.hex_66.Thm_Formalism_L2_G_Model_TS_cwl_coeff_coeffT
-- name    : Formalism.L2.G.Model.TS.cwl_coeff_coeffT
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:18:25.428746+00:00
-- url     : https://prove2.me/theorems/0b66ceec-1b6f-4ab8-b3d0-eae2d904a08c
-- title:
--   TS: cwl coeff coeff T
-- statement:
--   The TS construction uses the cwl coeff coeff T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TransposeWords/TransposeWordsProofs/CwlApplyWordAppendSingle.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TransposeWords/TransposeWordsProofs/CwlApplyWordAppendSingle.lean#L25-L35

import Definitions.hex_6c.hex_60.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FockPairingHighestWeight
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_fa.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_CwlApplyWordAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility
variable {R : Type*} [CommRing R] {r n : ℕ}

theorem Formalism.L2.G.Model.TS.cwl_coeff_coeffT (d m : Fin r × Fin n →₀ ℕ)
    (G : MvPolynomial (Fin r × Fin n) (MvPolynomial (Fin r × Fin n) R)) :
    coeff m (cwl_coeffT d G) = coeff d (coeff m G) := by sorry
