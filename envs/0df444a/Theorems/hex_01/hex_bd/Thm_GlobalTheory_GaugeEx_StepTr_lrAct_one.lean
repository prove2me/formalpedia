-- Prove2me | Theorems.hex_01.hex_bd.Thm_GlobalTheory_GaugeEx_StepTr_lrAct_one
-- name    : GlobalTheory.GaugeEx.StepTr.lrAct_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:32:11.799436+00:00
-- url     : https://prove2.me/theorems/01bd7eee-14f7-5a7e-9b03-e8ffb78868e1
-- title:
--   Step Tr: lr Act one
-- statement:
--   The Step Tr construction uses the lr Act one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryOneVectorStepCompatibleChangeOfBasis.lean#L107-L115

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_08.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreProductChangeOfBasisStatement
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_f4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupPointsEquivOfChangeOfBasisStatement
import Definitions.hex_57.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOneVectorStepCompatibleChangeOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.StepTr

theorem GlobalTheory.GaugeEx.StepTr.lrAct_one {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] {n M : ℕ}
    (g : GL (Fin M) S) : lrAct (g : Matrix (Fin M) (Fin M) S) (1 : Matrix (Fin n) (Fin n) S) =
      tupHomeo g := by sorry
