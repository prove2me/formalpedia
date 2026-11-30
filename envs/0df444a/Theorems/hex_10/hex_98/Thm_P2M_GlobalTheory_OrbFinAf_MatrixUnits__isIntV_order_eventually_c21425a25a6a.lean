-- Prove2me | Theorems.hex_10.hex_98.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_order_eventually_c21425a25a6a
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_order_eventually_c21425a25a6a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:13:25.618105+00:00
-- url     : https://prove2.me/theorems/10982482-506b-429d-9930-a1440f606d6e
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  is Int V order eventually c21425a25a6a: P2 M Global Theory Orb Fin Af Matrix Units  is Int V order eventually c21425a25a6a
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  is Int V order eventually c21425a25a6a construction uses the P2 M Global Theory Orb Fin Af Matrix Units  is Int V order eventually c21425a25a6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L25-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L25-L43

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

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_order_eventually_c21425a25a6a (p : ℕ) [Fact p.Prime] (G : HTGroup p) (OB : Subring G.C)
    (hfin : Module.Finite ℤ OB) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ x ∈ OB, IsIntV G v ((1 : Qv v) ⊗ₜ[ℚ] x) := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«isIntV_order_eventually» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__isIntV_order_eventually_c21425a25a6a
