-- Prove2me | Theorems.hex_0c.hex_0b.Thm_GlobalTheory_ProjVar_Var_ample_nsmul
-- name    : GlobalTheory.ProjVar.Var.ample_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:55:16.678337+00:00
-- url     : https://prove2.me/theorems/0c0bb000-86f7-5088-b7cd-a513b78395be
-- title:
--   Var: ample nsmul
-- statement:
--   The Var construction uses the ample nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleNsmul.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleNsmul.lean#L10-L14

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_81.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmul
import Theorems.hex_77.hex_02.Thm_GlobalTheory_SS_AmpCub_ample
import Theorems.hex_91.hex_03.Thm_GlobalTheory_VeryAmplePow_ample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.CechPic GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var

theorem GlobalTheory.ProjVar.Var.ample_nsmul : ∀ (F : Type) [Field F] (Y : Var F) (Δ : Y.Dv) (n : ℕ), 0 < n → Y.ample Δ → Y.ample (n • Δ) := by sorry
