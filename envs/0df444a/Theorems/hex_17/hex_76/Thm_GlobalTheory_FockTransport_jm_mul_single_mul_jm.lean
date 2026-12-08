-- Prove2me | Theorems.hex_17.hex_76.Thm_GlobalTheory_FockTransport_jm_mul_single_mul_jm
-- name    : GlobalTheory.FockTransport.jm_mul_single_mul_jm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:28:09.742943+00:00
-- url     : https://prove2.me/theorems/17766155-f592-5087-a525-42edf1a404f4
-- title:
--   Fock Transport: jm mul single mul jm
-- statement:
--   The Fock Transport construction uses the jm mul single mul jm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockRealPointTransportContinuousIntegral.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockRealPointTransportContinuousIntegral.lean#L29-L34

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_6f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockRealPointTransportContinuousIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransport
variable {D : D7}

theorem GlobalTheory.FockTransport.jm_mul_single_mul_jm {m n : ℕ} (εB : Fin m → Bool) (εA : Fin n → Bool) (i : Fin m) (j : Fin n) :
    Formalism.REAL.Jm εB * Matrix.single i j (1 : ℂ) * Formalism.REAL.Jm εA =
      Matrix.single i j (((sg (εB i) * sg (εA j) : ℝ)) : ℂ) := by sorry
