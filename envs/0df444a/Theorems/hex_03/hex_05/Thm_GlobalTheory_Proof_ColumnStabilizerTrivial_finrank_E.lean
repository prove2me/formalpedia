-- Prove2me | Theorems.hex_03.hex_05.Thm_GlobalTheory_Proof_ColumnStabilizerTrivial_finrank_E
-- name    : GlobalTheory.Proof.ColumnStabilizerTrivial.finrank_E
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:39:56.09697+00:00
-- url     : https://prove2.me/theorems/03052db0-56ad-5b3b-b229-ed59dff5d8bc
-- title:
--   Column Stabilizer Trivial: finrank E
-- statement:
--   The Column Stabilizer Trivial construction uses the finrank E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnStabilizerTrivial.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ColumnStabilizerTrivial.lean#L20-L23

import Mathlib
import Definitions.hex_99.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ConjugacyRepresentativeSystems
import Definitions.hex_b6.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnStabilizerTrivial
import Theorems.hex_6b.hex_91.Thm_Formalism_L2_Col_Fields_Ok_finrank_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.ConjugacyRepresentativeSystems
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ColumnStabilizerTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Proof.ColumnStabilizerTrivial.finrank_E (D : D7) : Module.finrank ℚ D.host.E = 2 * D.R.f := by sorry
