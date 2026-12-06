-- Prove2me | solution 2 for GlobalTheory.VolMaxK.continuous_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:20.570336+00:00
-- url     : https://prove2.me/submissions/572e6298-e7aa-430c-b70e-6c38b98c6923

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_a7.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoOfSqueeze
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInterStatement
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeWholeGroupStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_9b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeUnitaryMaximalCompactEqProd
import Theorems.hex_4c.hex_d0.Thm_GlobalTheory_VolMaxK_continuous_uMat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_dd.hex_60.Thm_GlobalTheory_GaugeConst_continuous_uMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.VolMaxK
open Formalism.REAL hiding volU
open GlobalTheory.GaugeProd
variable {n p q : ℕ}
namespace GlobalTheory.VolMaxK
theorem _root_.solution {ε : Fin n → Bool} (e : Fin p ⊕ Fin q ≃ Fin n) (hJ : Jm ε = blk e 1 (-1)) :
    Continuous (emb e hJ) := by
  refine continuous_induced_rng.2 ?_
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun x : UJ (allPos p) × UJ (allPos q) => blk e (uMat x.1) (uMat x.2)
    exact ((continuous_uMat.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (continuous_uMat.comp continuous_snd)).matrix_submatrix _ _
  · show Continuous fun x : UJ (allPos p) × UJ (allPos q) => blk e (uMat x.1⁻¹) (uMat x.2⁻¹)
    exact ((continuous_uMat.comp continuous_fst.inv).matrix_fromBlocks continuous_const continuous_const
      (continuous_uMat.comp continuous_snd.inv)).matrix_submatrix _ _
end GlobalTheory.VolMaxK
