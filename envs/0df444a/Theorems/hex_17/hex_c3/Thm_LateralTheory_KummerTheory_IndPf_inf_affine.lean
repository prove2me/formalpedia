-- Prove2me | Theorems.hex_17.hex_c3.Thm_LateralTheory_KummerTheory_IndPf_inf_affine
-- name    : LateralTheory.KummerTheory.IndPf.inf_affine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:02.86506+00:00
-- url     : https://prove2.me/theorems/17c3bcf5-e724-4767-ac1d-78c50996bd1f
-- title:
--   Ind Pf: inf affine
-- statement:
--   The Ind Pf construction uses the inf affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ISupFinSuccEq.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ISupFinSuccEq.lean#L17-L19

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_55.hex_f3.Def_Development_EtaleCohomology_KummerTheory_ISupFinSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.IndPf
open LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.IndPf.inf_affine {Y : Scheme.{0}} {R : CommRingCat.{0}} (q : Y ⟶ Spec R) [IsSeparated q]
    {V₁ V₂ : Y.Opens} (h1 : IsAffineOpen V₁) (h2 : IsAffineOpen V₂) : IsAffineOpen (V₁ ⊓ V₂) := by sorry
