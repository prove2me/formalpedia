-- Prove2me | Theorems.hex_20.hex_f9.Thm_Formalism_IndefR_Fock_Norm_conj_inv_ofReal
-- name    : Formalism.IndefR.Fock.Norm.conj_inv_ofReal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:09:21.769863+00:00
-- url     : https://prove2.me/theorems/20f952e4-ea26-5101-9fb9-70ed35a029a9
-- title:
--   Norm: conj inv of Real
-- statement:
--   The Norm construction uses the conj inv of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjInvOfReal.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjInvOfReal.lean#L16-L17

import Definitions.hex_53.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealPlaceImaginaryGeneratorReEqZero
import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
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
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Norm
open Formalism.IndefR.Fock.Sk Formalism.IndefR.Fock.CCR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Fock.Norm.conj_inv_ofReal (x : ℝ) : starRingEnd ℂ ((x : ℂ)⁻¹) = (x : ℂ)⁻¹ := by sorry
