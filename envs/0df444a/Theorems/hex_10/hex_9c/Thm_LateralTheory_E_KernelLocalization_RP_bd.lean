-- Prove2me | Theorems.hex_10.hex_9c.Thm_LateralTheory_E_KernelLocalization_RP_bd
-- name    : LateralTheory.E.KernelLocalization.RP_bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T15:56:10.768149+00:00
-- url     : https://prove2.me/theorems/109c87ee-e328-533a-bf3b-27d2d447f4b6
-- title:
--   Kernel Localization: RP bd
-- statement:
--   The Kernel Localization construction uses the RP bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushColim.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushColim.lean#L30-L32

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_36.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_KillKerPf
import Definitions.hex_ce.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_PushColim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization

theorem LateralTheory.E.KernelLocalization.RP_bd (q : ℕ) (i m n : ℤ) (hm : 1 + m = n) {D Y E Z : CommRingCat.{0}} (φ : D ⟶ Y) (e : D ⟶ E) (u : Y ⟶ Z)
    (ψ : E ⟶ Z) (h : φ ≫ u = e ≫ ψ) (y) :
    RP q i n φ e u ψ h (bd _ _ _ m n hm y) = bd _ _ _ m n hm (PP q i m u y) := by sorry
