-- Prove2me | Theorems.hex_44.hex_f3.Thm_Formalism_IndefR_Fock_DRho_hasFDerivAt_G
-- name    : Formalism.IndefR.Fock.DRho.hasFDerivAt_G
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:06:27.552205+00:00
-- url     : https://prove2.me/theorems/44f3a970-c6a9-551d-8a99-8c44eb38bfcd
-- title:
--   DRho: has FDeriv At G
-- statement:
--   The DRho construction uses the has FDeriv At G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L584-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L584-L586

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fock.DRho.hasFDerivAt_G {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (x : WO S T) (u : V D T.rank S.rank) :
    HasFDerivAt (G f x) (fderiv ℝ (G f x) u) u := by sorry
