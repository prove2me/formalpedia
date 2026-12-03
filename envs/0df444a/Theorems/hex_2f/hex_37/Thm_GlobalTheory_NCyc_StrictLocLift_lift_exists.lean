-- Prove2me | Theorems.hex_2f.hex_37.Thm_GlobalTheory_NCyc_StrictLocLift_lift_exists
-- name    : GlobalTheory.NCyc.StrictLocLift.lift_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:30:09.725441+00:00
-- url     : https://prove2.me/theorems/2f372f63-975f-511f-b73f-e3daf13f0d24
-- title:
--   Strict Loc Lift: lift exists
-- statement:
--   The Strict Loc Lift construction uses the lift exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingHomOfIsStrictHenselisation.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsRingHomOfIsStrictHenselisation.lean#L23-L33

import Mathlib
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveResidueCompEtaleHenselian
import Definitions.hex_13.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FlatMapMaximalIdealIsSeparable
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomOfIsStrictHenselisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.NCyc GlobalTheory.NCyc.StrictLocLift

theorem GlobalTheory.NCyc.StrictLocLift.lift_exists {R Q T : Type} [CommRing R] [CommRing Q] [CommRing T] [HenselianLocalRing T]
    (tQ : R →+* Q) (htQ : tQ.Etale) (b : R →+* T) (ψ : Q →+* ResidueField T)
    (hψ : ψ.comp tQ = (residue T).comp b) :
    ∃ g : Q →+* T, g.comp tQ = b ∧ (residue T).comp g = ψ := by sorry
