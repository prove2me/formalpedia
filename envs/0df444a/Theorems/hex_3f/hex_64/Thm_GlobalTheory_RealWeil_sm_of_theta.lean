-- Prove2me | Theorems.hex_3f.hex_64.Thm_GlobalTheory_RealWeil_sm_of_theta
-- name    : GlobalTheory.RealWeil.sm_of_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:13:02.732217+00:00
-- url     : https://prove2.me/theorems/3f64124d-f3e3-5c91-98f7-cdea4de97ce6
-- title:
--   Real Weil: sm of theta
-- statement:
--   The Real Weil construction uses the sm of theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralEqOfNorms.lean#L154-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralEqOfNorms.lean#L154-L166

import Mathlib
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSetStatement
import Definitions.hex_0f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitianStatement
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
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
open scoped TensorProduct Kronecker ContDiff ComplexOrder BoundedContinuousFunction
open GlobalTheory GlobalTheory.RealWeil
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}

theorem GlobalTheory.RealWeil.sm_of_theta (h : Chart θ σ) (hψ : IsStdChar D ψ (-1)) (F : BB ψ S T) (hF : IsThetaFunO ψ S T F.1) :
    GlobalTheory.RealWeil.Sm (rhoV hψ σ S T) F := by sorry
