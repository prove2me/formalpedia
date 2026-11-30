-- Prove2me | Theorems.hex_11.hex_ac.Thm_P2M_Formalism_MainNotions_BridgeLemma__card_orbit_mul_card_stabilizer_0106435ff952
-- name    : P2M_Formalism_MainNotions_BridgeLemma__card_orbit_mul_card_stabilizer_0106435ff952
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:58:44.733232+00:00
-- url     : https://prove2.me/theorems/11acb223-ddd9-5471-9ae9-12d47620ec9c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  card orbit mul card stabilizer 0106435ff952: P2 M Formalism Main Notions Bridge Lemma  card orbit mul card stabilizer 0106435ff952
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  card orbit mul card stabilizer 0106435ff952 construction uses the P2 M Formalism Main Notions Bridge Lemma  card orbit mul card stabilizer 0106435ff952 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/CardOrbitMulCardStabilizer.lean#L13-L23

import Definitions.hex_f4.hex_a3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfFibreStructure
import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open MulAction
variable {Γ 𝒳 𝒴 : Type} [Group Γ] [MulAction Γ 𝒳] [MulAction Γ 𝒴]

theorem P2M_Formalism_MainNotions_BridgeLemma__card_orbit_mul_card_stabilizer_0106435ff952 (A : Subgroup Γ) (x : 𝒳) (hle : stabilizer Γ x ≤ A) :
    Nat.card (orbit A x) * Nat.card (stabilizer Γ x) = Nat.card A := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«card_orbit_mul_card_stabilizer» := P2M_Formalism_MainNotions_BridgeLemma__card_orbit_mul_card_stabilizer_0106435ff952
