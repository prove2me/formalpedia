-- Prove2me | solution 1 for GlobalTheory.UnitaryRestr.proj_compArch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:34.301981+00:00
-- url     : https://prove2.me/submissions/0d189a9d-ace9-4e24-9e04-5ddba6e740b6

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_f7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajorantStabilizerIwasawaLine
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCommutesMajorant
import Definitions.hex_b7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalStabilizerMem
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_39.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedProductUnitaryGroup
import Theorems.hex_8a.hex_43.Thm_GlobalTheory_UnitaryRestr_proj_idemU_apply
import Theorems.hex_da.hex_24.Thm_GlobalTheory_AdelicU_matHom_apply
import Theorems.hex_32.hex_30.Thm_GlobalTheory_AutFunCompare_HA_ext
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_69.hex_7d.Thm_GlobalTheory_ThK_ConeEuler_SuppOne_evFin_eInf
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.UnitaryRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnitaryRestr
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : Pl F) (x : UA σ J) :
    proj σ Jᵀ v (toG J (compArch σ J x)) = 1 :=
  GlobalTheory.AutFunCompare.HA_ext σ Jᵀ fun r s => by
    rw [← matHom_apply, ← matHom_apply]
    rw [compArch, proj_idemU_apply, map_sub, map_one, SuppOne.evFin_eInf, sub_zero, zero_smul, zero_add, one_smul,
      map_one, Units.val_one]
end GlobalTheory.UnitaryRestr
