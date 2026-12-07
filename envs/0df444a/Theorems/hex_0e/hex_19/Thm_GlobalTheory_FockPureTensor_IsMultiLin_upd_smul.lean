-- Prove2me | Theorems.hex_0e.hex_19.Thm_GlobalTheory_FockPureTensor_IsMultiLin_upd_smul
-- name    : GlobalTheory.FockPureTensor.IsMultiLin.upd_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:10:10.000746+00:00
-- url     : https://prove2.me/theorems/0e19baed-c41b-51c4-bf5b-900afdadfd4a
-- title:
--   Is Multi Lin: upd smul
-- statement:
--   The Is Multi Lin construction uses the upd smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsPureTensors.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsPureTensors.lean#L31-L35

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_84.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorLinearInFactorAndHeisenbergDerivRealStatement
import Definitions.hex_04.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_APlusComm
import Definitions.hex_33.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsPureTensors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockPureTensor
variable {ι κ V : Type} [DecidableEq κ] [AddCommGroup V] [Module ℂ V] {Pu : (κ → V) → V → Prop}

theorem GlobalTheory.FockPureTensor.IsMultiLin.upd_smul (h : IsMultiLin Pu) {x : κ → V} {q : κ} {a f : V} (c : ℂ)
    (h1 : Pu (Function.update x q a) f) : Pu (Function.update x q (c • a)) (c • f) := by sorry
