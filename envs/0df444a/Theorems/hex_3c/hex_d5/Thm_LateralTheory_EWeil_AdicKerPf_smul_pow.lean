-- Prove2me | Theorems.hex_3c.hex_d5.Thm_LateralTheory_EWeil_AdicKerPf_smul_pow
-- name    : LateralTheory.EWeil.AdicKerPf.smul_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:10.155953+00:00
-- url     : https://prove2.me/theorems/3cd56157-ba68-5f92-898c-56b7961adc56
-- title:
--   Adic Ker Pf: smul pow
-- statement:
--   The Adic Ker Pf construction uses the smul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/AdicKerPf.lean#L23-L27

import Definitions.hex_6e.hex_02.Def_Development_EtaleCohomology_KummerTheory_AdicLimPf
import Definitions.hex_39.hex_a2.Def_Development_EtaleCohomology_WeilConjectures_AdicKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite GlobalTheory.EtC LateralTheory.KummerTheory
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.AdicKerPf

theorem LateralTheory.EWeil.AdicKerPf.smul_pow {l : ℕ} [Fact l.Prime] {E : Spc} {n i : ℤ} (m b : ℕ) (v : HtL l m E n i) :
    ((l : ℤ_[l]) ^ b) • v = (show Ht (l ^ m) E n i from (l ^ b : ℕ) • v) := by sorry
