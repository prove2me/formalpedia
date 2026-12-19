-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.coneLawB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T15:03:29.987944+00:00
-- url     : https://prove2.me/submissions/9dca5845-1edb-4b03-9060-722367e167ee

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_51.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartStabilizerStatement
import Definitions.hex_21.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIntegralStatement
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartIdentityStatement
import Definitions.hex_65.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLawSecondOfHyp
import Theorems.hex_f7.hex_f3.Thm_GlobalTheory_ThK_LemF_coneB_mem_SB
import Theorems.hex_5a.hex_db.Thm_GlobalTheory_T_config_b_local_part_identity
import Theorems.hex_15.hex_0c.Thm_GlobalTheory_T_config_b_local_part_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
namespace GlobalTheory.ThK.LemF
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ConeLawB := by
  intro hP F E _ _ _ _ _ σ B a b G G₁ H H' cfg e' he' ei' ev' hloc K hK X om om' om₁ om₁' T T₁ v μK μ hμK hμ
  exact ⟨coneB_mem_SB hP F E σ B a b G G₁ H H' cfg e' he' ei' ev' hloc K hK X om om' om₁ om₁' T T₁ v μK μ hμK hμ,
    GlobalTheory.T.config_b_local_part_integral hP F E σ B a b G G₁ H H' cfg e' he' ei' ev' hloc K hK X om om' om₁ om₁' T T₁ v μK μ hμK hμ,
    GlobalTheory.T.config_b_local_part_identity hP F E σ B a b G G₁ H H' cfg e' he' ei' ev' hloc K hK X om om' om₁ om₁' T T₁ v μK μ hμK hμ⟩
end GlobalTheory.ThK.LemF
