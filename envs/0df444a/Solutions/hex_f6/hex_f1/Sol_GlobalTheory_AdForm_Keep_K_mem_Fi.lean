-- Prove2me | solution 1 for GlobalTheory.AdForm.Keep.K_mem_Fi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:17:51.117497+00:00
-- url     : https://prove2.me/submissions/2c3382d5-4505-4141-bad7-f760679967c9

import Mathlib
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_8b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SameCosetOfMemCosetIn
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_71.hex_eb.Def_Formalism_LocalToGlobal_Columns_ChainOneP
import Definitions.hex_36.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerFormValueStepStatement
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Definitions.hex_2c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleOffPrimesEmpty
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_AdForm_Keep_kmap_val
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_77.hex_a2.Thm_GlobalTheory_T_stabilizer_form_value_step
import Theorems.hex_83.hex_18.Thm_PI_KLW_Unimod_smul_mem
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Keep
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open scoped Classical
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
namespace GlobalTheory.AdForm.Keep
theorem _root_.solution (I : TC B X) (h : I.Ok) (hP : TC.Pins B X) (ht : I.IsTw) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (i : ℕ)
    (hi : i < B.R.m) : ∀ φ ∈ (I.stp u I.mu0 i).Fi B.fields.emb B.embLL (lamT (B.hcW u) i),
      (I.chain l u I.mu0).K i φ ∈ (I.stp u I.mu0 (i + 1)).Fi B.fields.emb B.embLL (lamT (B.hcW u) (i + 1)) := by
  intro φ hφ c'
  let _ := (I.chain l u I.mu0).clsFin i
  have hK : (I.chain l u I.mu0).K i φ c' = ∑ c, (I.chain l u I.mu0).wt i c • (I.chain l u I.mu0).Kmap i c c' (φ c) := rfl
  rw [hK]
  refine ⟨Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (kmap_val I l u I.mu0 i hi c c' _ (hφ c).1), fun g => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, GlobalTheory.T.stabilizer_form_value_step I h hP ht l Z u i hi c c' g _ (hφ c).1]
end GlobalTheory.AdForm.Keep
