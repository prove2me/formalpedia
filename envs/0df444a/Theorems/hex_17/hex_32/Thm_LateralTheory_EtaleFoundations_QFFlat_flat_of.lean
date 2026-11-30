-- Prove2me | Theorems.hex_17.hex_32.Thm_LateralTheory_EtaleFoundations_QFFlat_flat_of
-- name    : LateralTheory.EtaleFoundations.QFFlat.flat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:43:24.263685+00:00
-- url     : https://prove2.me/theorems/17322b86-6581-583f-a967-c2a31aa53e1a
-- title:
--   QFFlat: flat of
-- statement:
--   The QFFlat construction uses the flat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ZmodInjectiveModuleFlatHolds.lean#L76-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ZmodInjectiveModuleFlatHolds.lean#L76-L107

import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_c1.hex_5b.Def_Development_EtaleCohomology_TateTwists_ZmodInjectiveModuleFlatHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.QFFlat
universe u v
open TensorProduct

theorem LateralTheory.EtaleFoundations.QFFlat.flat_of {R : Type u} {M : Type v} [CommRing R] [Small.{v} R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M]
    (hM : Module.Injective R M)
    (hP : ∀ a : R, ∃ b : R, b * a = 0 ∧ ∀ r : R, r * b = 0 → ∃ c, c * a = r) : Module.Flat R M := by sorry
