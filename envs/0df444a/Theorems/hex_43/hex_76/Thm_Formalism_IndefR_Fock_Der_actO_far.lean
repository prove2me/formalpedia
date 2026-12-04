-- Prove2me | Theorems.hex_43.hex_76.Thm_Formalism_IndefR_Fock_Der_actO_far
-- name    : Formalism.IndefR.Fock.Der.actO_far
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:55.23976+00:00
-- url     : https://prove2.me/theorems/43762051-ecd2-50a2-9f09-6f8f9748f0fb
-- title:
--   Der: act O far
-- statement:
--   The Der construction uses the act O far property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1263-L1284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/QuadraticOperatorPureTensor.lean#L1263-L1284

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Fock.DRho
open scoped TensorProduct

theorem Formalism.IndefR.Fock.Der.actO_far {S T : HSp D} {τ : D.what₂.Tau} {g : GA D S} {h : GA D T} (hg : AtOnly S τ g) (hh : AtOnly T τ h)
    (w : WO S T) (hw : compAt (Eqv.thetaC D) τ w = 0) : actO S T g h w = w := by sorry
