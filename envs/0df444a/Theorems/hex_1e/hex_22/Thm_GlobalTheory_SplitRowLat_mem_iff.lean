-- Prove2me | Theorems.hex_1e.hex_22.Thm_GlobalTheory_SplitRowLat_mem_iff
-- name    : GlobalTheory.SplitRowLat.mem_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:16:13.381501+00:00
-- url     : https://prove2.me/theorems/1e22454c-8568-58fd-9c2e-d9b1f4603461
-- title:
--   Split Row Lat: mem iff
-- statement:
--   The Split Row Lat construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjPartMemCompletedSelfDualLatticeIffSplitPlace.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjPartMemCompletedSelfDualLatticeIffSplitPlace.lean#L116-L132

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_a7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjMemCompletedLatticeIffDualSplitPlace
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitProjAdeleComponentChartPropertiesStatement
import Definitions.hex_61.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceColumnMemCompletedLatticeIffFrameIntegStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjPartMemCompletedSelfDualLatticeIffSplitPlace
import Theorems.hex_54.hex_c8.Thm_GlobalTheory_SplitDualLat_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitRowLat
variable {D : D7}

theorem GlobalTheory.SplitRowLat.mem_iff (V : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (hΛ : IsSelfDualC V Λ) (x : Fin V.rank → AE D) :
    (fun i => finPart D (x i)) ∈ latHat D.host.F D.host.E (Λ : Set (Fin V.rank → D.host.E)) ↔
      ∀ z : Fin V.rank → AE D,
        (fun i => finPart D (z i)) ∈ latHat D.host.F D.host.E (Λ : Set (Fin V.rank → D.host.E)) →
          finPart D (GlobalTheory.SplitDualLat.form V x z) ∈ intAE D := by sorry
