-- Prove2me | Theorems.hex_35.hex_5f.Thm_GlobalTheory_T_card_residue_field_totally_real_type_prime
-- name    : GlobalTheory.T.card_residue_field_totally_real_type_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T14:11:56.673346+00:00
-- url     : https://prove2.me/theorems/355f728b-ebd9-5ec9-99c1-2cfb808dff37
-- title:
--   T: card residue field totally real type prime
-- statement:
--   The T construction uses the card residue field totally real type prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CardResidueFieldTotallyRealTypePrimeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CardResidueFieldTotallyRealTypePrimeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_dd.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardResidueFieldTotallyRealTypePrime
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_b2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CardResidueFieldTotallyRealTypePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_residue_field_totally_real_type_prime : ∀ (D : D7) (i : Fin 2) (v : HeightOneSpectrum (𝓞 D.host.F)), (D.host.g i : 𝓞 D.host.F) ∈ v.asIdeal → Nat.card (kv D.host.F v) = D.host.g i := by sorry
