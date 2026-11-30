-- Prove2me | Theorems.hex_20.hex_4b.Thm_LateralTheory_EtaleFoundations_FirstChernUniqueness_sub_res
-- name    : LateralTheory.EtaleFoundations.FirstChernUniqueness.sub_res
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:30:16.698133+00:00
-- url     : https://prove2.me/theorems/204b2c40-eea7-5783-bb3e-2330fedc23c8
-- title:
--   First Chern Uniqueness: sub res
-- statement:
--   The First Chern Uniqueness construction uses the sub res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsQthRootOfUnitWhenQInvertible.lean#L17-L20

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FirstChernUniqueness

theorem LateralTheory.EtaleFoundations.FirstChernUniqueness.sub_res {E : Spc} {N : ℕ} {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    (x.res g).sub j l h = (x.sub j l h).res g := by sorry
