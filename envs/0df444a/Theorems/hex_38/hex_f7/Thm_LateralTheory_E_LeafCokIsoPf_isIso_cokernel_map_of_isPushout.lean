-- Prove2me | Theorems.hex_38.hex_f7.Thm_LateralTheory_E_LeafCokIsoPf_isIso_cokernel_map_of_isPushout
-- name    : LateralTheory.E.LeafCokIsoPf.isIso_cokernel_map_of_isPushout
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:05.726892+00:00
-- url     : https://prove2.me/theorems/38f70bc1-ff07-4f25-9997-3a51c07aa8e4
-- title:
--   Leaf Cok Iso Pf: is Iso cokernel map of is Pushout
-- statement:
--   The Leaf Cok Iso Pf construction uses the is Iso cokernel map of is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCokIsoPf.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCokIsoPf.lean#L8-L21

import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Definitions.hex_7e.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafCokIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LeafCokIsoPf

theorem LateralTheory.E.LeafCokIsoPf.isIso_cokernel_map_of_isPushout {C : Type*} [Category C] [HasZeroMorphisms C]
    {K' L' K L : C} (a : K' ⟶ L') (u : K' ⟶ K) (v : L' ⟶ L) (b : K ⟶ L)
    [HasCokernel a] [HasCokernel b] (w : a ≫ v = u ≫ b) (h : IsPushout a u v b) :
    IsIso (cokernel.map a b u v w) := by sorry
