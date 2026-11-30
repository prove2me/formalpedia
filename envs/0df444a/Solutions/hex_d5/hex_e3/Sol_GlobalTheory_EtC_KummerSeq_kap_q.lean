-- Prove2me | solution 1 for GlobalTheory.EtC.KummerSeq.kap_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:02:36.626546+00:00
-- url     : https://prove2.me/submissions/a0aae0b7-b8e8-4d1b-bcc4-0cb262fc1158

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwist
import Theorems.hex_11.hex_c2.Thm_GlobalTheory_EtC_KummerSeq_sec_map_smul
import Theorems.hex_4f.hex_bf.Thm_GlobalTheory_EtC_KummerSeq_sec_map_comp
import Theorems.hex_78.hex_78.Thm_GlobalTheory_EtC_KummerSeq_sec_q_smul
import Theorems.hex_ea.hex_59.Thm_GlobalTheory_EtC_KummerSeq_kap_nsmul
import Theorems.hex_50.hex_55.Thm_GlobalTheory_T_bigEtaleModuleSheaf_mono_epi_iff_sections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
namespace GlobalTheory.EtC.KummerSeq
theorem _root_.solution : kap q ≫ ((q : ℤ) • 𝟙 Gm) = 0 := by
  refine (GlobalTheory.T.bigEtaleModuleSheaf_mono_epi_iff_sections ℤ _).2.2.2 0 (fun U a => ?_)
  rw [sec_map_comp, sec_map_smul]
  show ((q : ℕ) : ℤ) • Sec.map (kap q) a = Sec.map 0 a
  have h0 : (q • a : Sec (Rt q) U) = 0 := sec_q_smul (tw q 1) U a
  rw [natCast_zsmul, ← kap_nsmul]
  show ((kap q).hom.app (op U)).hom (q • a) = ((0 : Rt q ⟶ Gm).hom.app (op U)).hom a
  rw [h0, map_zero]
  rfl
end GlobalTheory.EtC.KummerSeq
