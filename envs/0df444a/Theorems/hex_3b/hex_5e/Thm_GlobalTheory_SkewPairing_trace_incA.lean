-- Prove2me | Theorems.hex_3b.hex_5e.Thm_GlobalTheory_SkewPairing_trace_incA
-- name    : GlobalTheory.SkewPairing.trace_incA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T20:55:23.691293+00:00
-- url     : https://prove2.me/theorems/3b5e1b28-c2ec-5848-bc08-6bdd074af6fa
-- title:
--   Skew Pairing: trace inc A
-- statement:
--   The Skew Pairing construction uses the trace inc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SkewHermitianTracePairingStandardCharacterPerfec.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SkewHermitianTracePairingStandardCharacterPerfec.lean#L19-L22

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_87.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SkewHermitianTracePairingStandardCharacterPerfec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_15.hex_19.Thm_GlobalTheory_BesselChar_trace_incA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SkewPairing
variable {D : D7}

theorem GlobalTheory.SkewPairing.trace_incA (x : D.host.E) :
    Algebra.trace (AF D.host.F) (AE D) (incA D x) =
      algebraMap D.host.F (AF D.host.F) (Algebra.trace D.host.F D.host.E x) := by sorry
