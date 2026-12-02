-- Prove2me | Theorems.hex_08.hex_f9.Thm_LateralTheory_E_CechSigma_xy1Pf_Yo_eW_base
-- name    : LateralTheory.E.CechSigma_xy1Pf_Yo.eW_base
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:25.602779+00:00
-- url     : https://prove2.me/theorems/08f951d4-21ae-57e9-81db-842454076a24
-- title:
--   Cech Sigma xy1 Pf Yo: e W base
-- statement:
--   The Cech Sigma xy1 Pf Yo construction uses the e W base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechYoneda.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechYoneda.lean#L22-L27

import Definitions.hex_5a.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_CechSigmaOf
import Definitions.hex_bd.hex_b5.Def_Development_EtaleCohomology_EtaleSheaves_CechYoneda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.CechSigma_xy1Pf_Yo
open LateralTheory.E.CechSigmaProof LateralTheory.E.CechSigma_xy1Pf_Lev

theorem LateralTheory.E.CechSigma_xy1Pf_Yo.eW_base {A B : Scheme.{0}} (p : A ⟶ B) (n : ℕ) :
    (eW p n).hom ≫ WidePullback.base _ = yoneda.map (WidePullback.base _) := by sorry
