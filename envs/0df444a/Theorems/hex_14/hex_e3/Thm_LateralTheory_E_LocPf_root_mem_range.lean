-- Prove2me | Theorems.hex_14.hex_e3.Thm_LateralTheory_E_LocPf_root_mem_range
-- name    : LateralTheory.E.LocPf.root_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:08.031646+00:00
-- url     : https://prove2.me/theorems/14e3366a-e6c6-5880-9613-bac78e65a023
-- title:
--   Loc Pf: root mem range
-- statement:
--   The Loc Pf construction uses the root mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicOfIsLocalization.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AicOfIsLocalization.lean#L8-L30

import Definitions.hex_a3.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_NormACPf
import Definitions.hex_d2.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_AicOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LocPf

theorem LateralTheory.E.LocPf.root_mem_range {A K : Type} [CommRing A] [CommRing K] [IsDomain K] (hA : GlobalTheory.EtC.AIC A) (φ : A →+* K) :
    ∀ (n : ℕ) (p : A[X]), p.natDegree = n → p.Monic → ∀ a : K, p.eval₂ φ a = 0 → ∃ b, φ b = a := by sorry
