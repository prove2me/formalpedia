-- Prove2me | Theorems.hex_34.hex_98.Thm_LateralTheory_CohomologicalPurity_GysinPf_fgt_pull
-- name    : LateralTheory.CohomologicalPurity.GysinPf.fgt_pull
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:46.603491+00:00
-- url     : https://prove2.me/theorems/349858e9-a3f8-4dfe-b6ec-a4f0c12c0366
-- title:
--   Gysin Pf: fgt pull
-- statement:
--   The Gysin Pf construction uses the fgt pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafGysinPf.lean#L45-L49

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.GysinPf

theorem LateralTheory.CohomologicalPurity.GysinPf.fgt_pull {q : ℕ} {P' P : Arrow Spc} (φ : P' ⟶ P) (n i : ℤ) (x : Hs q P n i) :
    Hs.fgt q P' n i (Hs.pull q φ n i x) = pull _ φ.right _ _ (Hs.fgt q P n i x) := by sorry
