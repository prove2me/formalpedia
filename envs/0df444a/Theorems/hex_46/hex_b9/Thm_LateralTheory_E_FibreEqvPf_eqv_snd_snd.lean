-- Prove2me | Theorems.hex_46.hex_b9.Thm_LateralTheory_E_FibreEqvPf_eqv_snd_snd
-- name    : LateralTheory.E.FibreEqvPf.eqv_snd_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:29.624158+00:00
-- url     : https://prove2.me/theorems/46b951ad-6a9f-53e5-a4fa-fcbc51652238
-- title:
--   Fibre Eqv Pf: eqv snd snd
-- statement:
--   The Fibre Eqv Pf construction uses the eqv snd snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibreEqvPf.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibreEqvPf.lean#L8-L12

import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf LateralTheory.E.FibStalkPf
open LateralTheory LateralTheory.E LateralTheory.E.FibreEqvPf

theorem LateralTheory.E.FibreEqvPf.eqv_snd_snd {q : ℕ} {i : ℤ} {Z S K L : Scheme.{0}} (c : Z ⟶ S) (t : L ⟶ S) (k : K ⟶ L) :
    Eqv _ (sch.map (pullback.snd (pullback.snd c t) k)) (tw q i) ↔ Eqv _ (sch.map (pullback.snd c (k ≫ t))) (tw q i) := by sorry
