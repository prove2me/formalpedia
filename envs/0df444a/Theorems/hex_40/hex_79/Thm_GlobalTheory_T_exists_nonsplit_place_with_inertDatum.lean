-- Prove2me | Theorems.hex_40.hex_79.Thm_GlobalTheory_T_exists_nonsplit_place_with_inertDatum
-- name    : GlobalTheory.T.exists_nonsplit_place_with_inertDatum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:08:53.571053+00:00
-- url     : https://prove2.me/theorems/40792a30-5447-5e55-8894-698c5e24367d
-- title:
--   T: exists nonsplit place with inert Datum
-- statement:
--   The T construction uses the exists nonsplit place with inert Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNonsplitPlaceWithInertDatumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsNonsplitPlaceWithInertDatumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatum
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNonsplitPlaceWithInertDatumStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nonsplit_place_with_inertDatum : ∀ (D : D7) (n : ℕ) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))), (∀ s : SplitPlace D.host.E, s.v ≠ v) → ∃ w : HeightOneSpectrum (𝓞 D.host.E), NG.OverPl w v ∧ ¬ IsSplitPl D.host w ∧ Nonempty (InertDatum D.host.E n v w) := by sorry
