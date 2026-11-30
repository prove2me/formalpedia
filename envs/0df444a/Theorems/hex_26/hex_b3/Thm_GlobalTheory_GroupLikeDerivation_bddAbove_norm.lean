-- Prove2me | Theorems.hex_26.hex_b3.Thm_GlobalTheory_GroupLikeDerivation_bddAbove_norm
-- name    : GlobalTheory.GroupLikeDerivation.bddAbove_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:01:21.206058+00:00
-- url     : https://prove2.me/theorems/26b3013f-44cc-5f0c-be7d-5acf95b728cd
-- title:
--   Group Like Derivation: bdd Above norm
-- statement:
--   The Group Like Derivation construction uses the bdd Above norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L34-L41

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  {M : Type} [AddCommGroup M] [Module ↥(intO C) M]

theorem GlobalTheory.GroupLikeDerivation.bddAbove_norm [Module.Finite ↥(intO C) M] (f : M →ₗ[↥(intO C)] C) :
    BddAbove (Set.range fun m => ‖f m‖) := by sorry
