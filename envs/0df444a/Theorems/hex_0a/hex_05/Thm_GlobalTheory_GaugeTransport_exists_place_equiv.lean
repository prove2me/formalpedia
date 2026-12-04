-- Prove2me | Theorems.hex_0a.hex_05.Thm_GlobalTheory_GaugeTransport_exists_place_equiv
-- name    : GlobalTheory.GaugeTransport.exists_place_equiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:59:32.425719+00:00
-- url     : https://prove2.me/theorems/0a051052-a13e-5cc8-a16b-a6517643dea5
-- title:
--   Gauge Transport: exists place equiv
-- statement:
--   The Gauge Transport construction uses the exists place equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L556-L617
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L556-L617

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport

theorem GlobalTheory.GaugeTransport.exists_place_equiv (I I' : AutInst) (e : I'.E ≃+* I.E) (A : Matrix (Fin I.n) (Fin I'.n) I.E)
    (A' : Matrix (Fin I'.n) (Fin I.n) I.E) (hn : I'.n = I.n)
    (h1 : A * A' = 1) (h2 : A' * A = 1) (hA : Aᴴ * I.J * A = I'.J.map e) (v : InfinitePlace I.F) :
    ∃ T : Formalism.REAL.UJ (I'.ε (placeEquiv I I' e v)) ≃ₜ* Formalism.REAL.UJ (I.ε v),
      (∀ g (γ : Matrix (Fin I'.n) (Fin I'.n) I'.E),
        uMat g = (I'.P (placeEquiv I I' e v))⁻¹ * γ.map (I'.φ (placeEquiv I I' e v)) *
            I'.P (placeEquiv I I' e v) ↔
          uMat (T g) = (I.P v)⁻¹ * (A * γ.map e * A').map (I.φ v) * I.P v) ∧
      ∀ c c' : ℝ, IsGauge (I.ε v) c → IsGauge (I'.ε (placeEquiv I I' e v)) c' →
        (ENNReal.ofReal c' • Formalism.REAL.muG (I'.ε (placeEquiv I I' e v))).map T =
          ENNReal.ofReal c • Formalism.REAL.muG (I.ε v) := by sorry
