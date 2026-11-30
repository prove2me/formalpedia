-- Prove2me | Theorems.hex_00.hex_1a.Thm_GlobalTheory_MixModel_Check_smul_cancel
-- name    : GlobalTheory.MixModel.Check.smul_cancel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:28:29.285855+00:00
-- url     : https://prove2.me/theorems/001a208a-ee34-5e00-ad71-eab1c676be7b
-- title:
--   Check: smul cancel
-- statement:
--   The Check construction uses the smul cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/MixedModelTargetHeisenbergAnisotropicPart.lean#L20-L24

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel GlobalTheory.MixModel.Check
open GlobalTheory.OrientedHeis HypDec
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem GlobalTheory.MixModel.Check.smul_cancel {R : Type} [CommRing R] {n k l : ℕ} {a c : R} (h : a * c = 1) (P G : Matrix (Fin n) (Fin n) R)
    (hP : P * G = 1) (y : Matrix (Fin n) (Fin k) R) (b : Matrix (Fin k) (Fin l) R) :
    a • (P * (c • (G * y) * b)) = y * b := by sorry
