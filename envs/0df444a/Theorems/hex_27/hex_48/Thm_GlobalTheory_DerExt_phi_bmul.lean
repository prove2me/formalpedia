-- Prove2me | Theorems.hex_27.hex_48.Thm_GlobalTheory_DerExt_phi_bmul
-- name    : GlobalTheory.DerExt.phi_bmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:06:53.367149+00:00
-- url     : https://prove2.me/theorems/2748134a-5709-4814-8877-fb3928a9d2c1
-- title:
--   Der Ext: phi bmul
-- statement:
--   The Der Ext construction uses the phi bmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationModIntegralExtensionPCube.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationModIntegralExtensionPCube.lean#L58-L63

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCube
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DerExt
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {ι : Type} [Fintype ι]
variable {B C : Subalgebra (O0 p) Ω} {u v : ι → Ω} {tr : Ω → Ω} {d : Ω → Ω}

theorem GlobalTheory.DerExt.phi_bmul (h : DualData B C u v tr) (hd : IsDer B d) {b x y : Ω} (hb : b ∈ B) (hx : x ∈ C)
    (hy : y ∈ C) :
    IsInt p (phi (D0 u v tr d) (b * x) y - b * phi (D0 u v tr d) x y) := by sorry
