-- Prove2me | Theorems.hex_14.hex_3b.Thm_P2M_GlobalTheory_ThK_EvLawA_incM_one__311881e9faf9
-- name    : P2M_GlobalTheory_ThK_EvLawA_incM_one__311881e9faf9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:34:53.791054+00:00
-- url     : https://prove2.me/theorems/143bddcf-bc1a-550f-9810-267d698480f2
-- title:
--   P2 M Global Theory Th K Ev Law A inc M one  311881e9faf9: P2 M Global Theory Th K Ev Law A inc M one  311881e9faf9
-- statement:
--   The P2 M Global Theory Th K Ev Law A inc M one  311881e9faf9 construction uses the P2 M Global Theory Th K Ev Law A inc M one  311881e9faf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLeviTranslationIdentity.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingLeviTranslationIdentity.lean#L35-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFirstVariableStatement
import Definitions.hex_2a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEvaluationZeroConeStatement
import Definitions.hex_3f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModelStatement
import Definitions.hex_34.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEtaStatement
import Definitions.hex_78.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentStatement
import Definitions.hex_31.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDoubleDescentModelsStatement
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Theorems.hex_3e.hex_b6.Thm_P2M_GlobalTheory_ArchUniq_Coord_incM_one__6e658920b2f8
import Theorems.hex_4c.hex_06.Thm_P2M_GlobalTheory_DoubledPlaneEmb_incM_one__1383086cfbcb
import Theorems.hex_94.hex_81.Thm_P2M_GlobalTheory_MixedLagrXW_incM_one__84568fef6e9e
import Theorems.hex_d1.hex_e7.Thm_P2M_GlobalTheory_ThK_PlaneEv_incM_one__0477468ef75c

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvLawA

theorem P2M_GlobalTheory_ThK_EvLawA_incM_one__311881e9faf9 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) :
    incM F (1 : Matrix (Fin n) (Fin n) E) = 1 := by sorry

alias «GlobalTheory».«ThK».«EvLawA».«incM_one'» := P2M_GlobalTheory_ThK_EvLawA_incM_one__311881e9faf9
