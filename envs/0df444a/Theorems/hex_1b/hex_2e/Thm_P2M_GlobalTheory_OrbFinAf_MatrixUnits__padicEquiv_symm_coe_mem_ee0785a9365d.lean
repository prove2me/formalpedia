-- Prove2me | Theorems.hex_1b.hex_2e.Thm_P2M_GlobalTheory_OrbFinAf_MatrixUnits__padicEquiv_symm_coe_mem_ee0785a9365d
-- name    : P2M_GlobalTheory_OrbFinAf_MatrixUnits__padicEquiv_symm_coe_mem_ee0785a9365d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:04:41.544882+00:00
-- url     : https://prove2.me/theorems/1b2e54ac-1b78-5f07-911d-9d90cb5d93c0
-- title:
--   P2 M Global Theory Orb Fin Af Matrix Units  padic Equiv symm coe mem ee0785a9365d: P2 M Global Theory Orb Fin Af Matrix Units  padic Equiv symm coe mem ee0785a9365d
-- statement:
--   The P2 M Global Theory Orb Fin Af Matrix Units  padic Equiv symm coe mem ee0785a9365d construction uses the P2 M Global Theory Orb Fin Af Matrix Units  padic Equiv symm coe mem ee0785a9365d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyIntegralMatrixUnitsAtPlaces.lean#L59-L65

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
open Rat.HeightOneSpectrum

theorem P2M_GlobalTheory_OrbFinAf_MatrixUnits__padicEquiv_symm_coe_mem_ee0785a9365d (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : AwayP p) [Fact (primesEquiv v.1 : ℕ).Prime]
    (r : ℤ_[(primesEquiv v.1 : ℕ)]) :
    (adicCompletion.padicEquiv v.1).symm (r : ℚ_[(primesEquiv v.1 : ℕ)]) ∈ v.1.adicCompletionIntegers ℚ := by sorry

alias «GlobalTheory».«OrbFinAf».«MatrixUnits₂».«padicEquiv_symm_coe_mem» := P2M_GlobalTheory_OrbFinAf_MatrixUnits__padicEquiv_symm_coe_mem_ee0785a9365d
