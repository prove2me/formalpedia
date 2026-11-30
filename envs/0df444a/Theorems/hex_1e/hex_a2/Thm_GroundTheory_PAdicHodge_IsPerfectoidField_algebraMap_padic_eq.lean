-- Prove2me | Theorems.hex_1e.hex_a2.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_algebraMap_padic_eq
-- name    : GroundTheory.PAdicHodge.IsPerfectoidField.algebraMap_padic_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:39.508372+00:00
-- url     : https://prove2.me/theorems/1ea29078-f64c-5f6c-b989-df02a1e89790
-- title:
--   Is Perfectoid Field: algebra Map padic eq
-- statement:
--   The Is Perfectoid Field construction uses the algebra Map padic eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlg.lean#L57-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlg.lean#L57-L57

import Mathlib
import Definitions.hex_9a.hex_c1.Def_GroundTheory_PAdicHodge_ThetaPlus
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Ideal WittVector IsLocalRing
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger K) p)
local notation "𝔹" => BDeRhamPlus (normInteger K) p

theorem GroundTheory.PAdicHodge.IsPerfectoidField.algebraMap_padic_eq : algebraMap ℚ_[p] 𝔹 = padicToBDeRhamPlus p := by sorry
