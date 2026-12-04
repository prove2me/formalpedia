-- Prove2me | Theorems.hex_0a.hex_1f.Thm_Formalism_IndefR_Fock_DRho_cA_tmul
-- name    : Formalism.IndefR.Fock.DRho.cA_tmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:18.752077+00:00
-- url     : https://prove2.me/theorems/0a1f7649-9d5c-51f2-826e-b534b2ad34fb
-- title:
--   DRho: c A tmul
-- statement:
--   The DRho construction uses the c A tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/ConjPurelyImaginaryGenerator.lean#L28-L28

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
variable (D)

theorem Formalism.IndefR.Fock.DRho.cA_tmul (a : AF D.host.F) (e : D.host.E) : cA D (a ⊗ₜ[D.host.F] e) = a ⊗ₜ[D.host.F] star e := by sorry
