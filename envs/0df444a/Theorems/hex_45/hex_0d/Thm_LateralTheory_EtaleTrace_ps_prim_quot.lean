-- Prove2me | Theorems.hex_45.hex_0d.Thm_LateralTheory_EtaleTrace_ps_prim_quot
-- name    : LateralTheory.EtaleTrace.ps_prim_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:45:17.175102+00:00
-- url     : https://prove2.me/theorems/450d5d44-0d77-5443-932f-74b5e765aac0
-- title:
--   Etale Trace: ps prim quot
-- statement:
--   The Etale Trace construction uses the ps prim quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/PrimSplitPf.lean#L25-L34

import Definitions.hex_20.hex_00.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfSplit
import Definitions.hex_d6.hex_18.Def_Development_EtaleCohomology_EtaleTrace_PrimSplitPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.ps_prim_quot {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ζ : A} (hq : IsUnit (q : A))
    (hζ : aeval ζ (cyclotomic q ℤ) = 0) (m : Ideal A) [m.IsMaximal] :
    IsPrimitiveRoot (Ideal.Quotient.mk m ζ) q := by sorry
