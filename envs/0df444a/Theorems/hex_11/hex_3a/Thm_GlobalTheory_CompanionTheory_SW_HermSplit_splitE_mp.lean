-- Prove2me | Theorems.hex_11.hex_3a.Thm_GlobalTheory_CompanionTheory_SW_HermSplit_splitE_mp
-- name    : GlobalTheory.CompanionTheory.SW.HermSplit.splitE_mp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:14:46.385376+00:00
-- url     : https://prove2.me/theorems/113a0ebe-02ff-5a0b-93de-371c28cb6061
-- title:
--   Herm Split: split E mp
-- statement:
--   The Herm Split construction uses the split E mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean#L102-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/CoordinateHomeomorphTensorProductMeasure.lean#L102-L124

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_cb.hex_89.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphTensorProductMeasure
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSplit

theorem GlobalTheory.CompanionTheory.SW.HermSplit.splitE_mp {R K : Type} [MeasurableSpace R] [MeasurableSpace K] (lam : Measure R) (κ : Measure K)
    [SigmaFinite lam] [SigmaFinite κ] (n : ℕ) :
    MeasurePreserving (splitE R K n)
      ((Measure.pi fun _ : Fin (n + 1) => lam).prod (Measure.pi fun _ : Pairs (n + 1) => κ))
      (lam.prod ((Measure.pi fun _ : Fin n => κ).prod
        ((Measure.pi fun _ : Fin n => lam).prod (Measure.pi fun _ : Pairs n => κ)))) := by sorry
