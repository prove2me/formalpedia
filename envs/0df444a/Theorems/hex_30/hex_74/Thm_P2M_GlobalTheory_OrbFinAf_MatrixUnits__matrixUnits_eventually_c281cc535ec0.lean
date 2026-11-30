-- Prove2me | Theorems.hex_30.hex_74.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__matrixUnits_eventually_c281cc535ec0
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__matrixUnits_eventually_c281cc535ec0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:03:54.095404+00:00
-- url     : https://prove2.me/theorems/30748671-877f-566b-934e-10bd62e19fc1
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  matrix Units eventually c281cc535ec0: P2 M Global Theory Orb Fin Af Matrix Units  matrix Units eventually c281cc535ec0
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  matrix Units eventually c281cc535ec0 construction uses the P2 M Global Theory Orb Fin Af Matrix Units  matrix Units eventually c281cc535ec0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L105-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L105-L138

import Mathlib
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntVZero
import Definitions.hex_39.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRing
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHom
import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_2e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinLocalOrderTensorPadicMatrixAlmostAllStatement
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulMemSpan
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralMatrixUnitsAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.MatrixUnits₂
open Rat.HeightOneSpectrum GlobalTheory.LKInvGood

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__matrixUnits_eventually_c281cc535ec0 : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p),
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∃ E : Fin G.n → Fin G.n → Qv v ⊗[ℚ] G.C,
      (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ∑ i, E i i = 1 ∧
      ∀ i j, IsIntV G v (E i j) := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«matrixUnits_eventually» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__matrixUnits_eventually_c281cc535ec0
