-- Prove2me | Theorems.hex_2f.hex_29.Thm_GlobalTheory_IsomLift_form_congr
-- name    : GlobalTheory.IsomLift.form_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:42.561953+00:00
-- url     : https://prove2.me/theorems/2f295cb2-7348-5fe0-a77e-8794102e59c6
-- title:
--   Isom Lift: form congr
-- statement:
--   The Isom Lift construction uses the form congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L72-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsLiftHermitianIsometryModLevelSelfDual.lean#L72-L84

import Mathlib
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_a7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsAdelicUnitaryTranslateStandardLattice
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTautologicalMarking
import Definitions.hex_78.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftHermitianIsometryModLevelSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsomLift
open NumberField Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open scoped Matrix
variable {R S : Type} [CommRing R] [StarRing R] [Ring S] [StarRing S] [Algebra R S] [StarModule R S]

theorem GlobalTheory.IsomLift.form_congr {n : ℕ} {M : R} (hM : star M = M) {A D : Matrix (Fin n) (Fin n) R} (h : star A * A = 1 + M • D)
    (x y s t : Fin n → R) : ∃ b : R,
      ∑ j, (A *ᵥ x + M • s) j * star ((A *ᵥ y + M • t) j) = ∑ j, x j * star (y j) + M * b := by sorry
