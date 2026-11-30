-- Prove2me | Theorems.hex_18.hex_67.Thm_Formalism_MainNotions_flipOneThree_Pf_rowAct_cancel_inv
-- name    : Formalism.MainNotions.flipOneThree.Pf.rowAct_cancel_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:12:44.986499+00:00
-- url     : https://prove2.me/theorems/186783fa-59f2-5e3c-9f35-4ac3f68a6a87
-- title:
--   Pf: row Act cancel inv
-- statement:
--   The Pf construction uses the row Act cancel inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsIffIntegral.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/MemInvariantSectionsIffIntegral.lean#L123-L125

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

theorem Formalism.MainNotions.flipOneThree.Pf.rowAct_cancel_inv {k n : ℕ} (g : Matrix (Fin k) (Fin k) K) (hg : IsUnit g.det)
    (F : MvPolynomial (Fin k × Fin n) K) : rowAct K g⁻¹ (rowAct K g F) = F := by sorry
