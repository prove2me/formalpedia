-- Prove2me | Theorems.hex_27.hex_b1.Thm_P2M_GlobalTheory_SphEis_ColImg_adMat_mul__14ab0ed1fa87
-- name    : P2M_GlobalTheory_SphEis_ColImg_adMat_mul__14ab0ed1fa87
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T05:45:59.030009+00:00
-- url     : https://prove2.me/theorems/27b13c83-ee37-5dd5-bed2-9b04bb91d33c
-- title:
--   P2 M Global Theory Sph Eis Col Img ad Mat mul  14ab0ed1fa87: P2 M Global Theory Sph Eis Col Img ad Mat mul  14ab0ed1fa87
-- statement:
--   The P2 M Global Theory Sph Eis Col Img ad Mat mul  14ab0ed1fa87 construction uses the P2 M Global Theory Sph Eis Col Img ad Mat mul  14ab0ed1fa87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L132-L133

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImages
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.ColImg
open Formalism.UG (cT_mul cT_one)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_SphEis_ColImg_adMat_mul__14ab0ed1fa87 {a b c : Type} [Fintype b] (X : Matrix a b E) (Y : Matrix b c E) :
    adMat F (X * Y) = adMat F X * adMat F Y := by sorry

alias «GlobalTheory».«SphEis».«ColImg».«adMat_mul'» := P2M_GlobalTheory_SphEis_ColImg_adMat_mul__14ab0ed1fa87
