-- Prove2me | Theorems.hex_0f.hex_28.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_iSup_fil
-- name    : GroundTheory.PAdicHodge.IsPerfectoidField.iSup_fil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:55:56.441805+00:00
-- url     : https://prove2.me/theorems/0f281dcb-e21f-4f00-a3dd-d259aa1ce327
-- title:
--   Is Perfectoid Field: i Sup fil
-- statement:
--   The Is Perfectoid Field construction uses the i Sup fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRField.lean#L200-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRField.lean#L200-L209

import Mathlib
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Ideal WittVector IsLocalRing
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
local notation "𝒪" => normInteger K
local notation "𝔸" => Localization.Away (p : WittVector p (PreTilt (normInteger K) p))
local notation "𝔹" => BDeRhamPlus (normInteger K) p
local notation "𝔹dR" => BDeRham (normInteger K) p
local notation "J" => RingHom.ker (fontaineThetaInvertP (normInteger K) p)
variable (K p)

theorem GroundTheory.PAdicHodge.IsPerfectoidField.iSup_fil : ⨆ i, fil K p i = ⊤ := by sorry
