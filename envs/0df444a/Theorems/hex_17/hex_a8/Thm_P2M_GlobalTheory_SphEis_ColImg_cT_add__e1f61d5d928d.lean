-- Prove2me | Theorems.hex_17.hex_a8.Thm_P2M_GlobalTheory_SphEis_ColImg_cT_add__e1f61d5d928d
-- name    : P2M_GlobalTheory_SphEis_ColImg_cT_add__e1f61d5d928d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:46:54.386231+00:00
-- url     : https://prove2.me/theorems/17a8ac71-5900-5e5a-9250-9404203f8a6d
-- title:
--   P2 M Global Theory Sph Eis Col Img c T add  e1f61d5d928d: P2 M Global Theory Sph Eis Col Img c T add  e1f61d5d928d
-- statement:
--   The P2 M Global Theory Sph Eis Col Img c T add  e1f61d5d928d construction uses the P2 M Global Theory Sph Eis Col Img c T add  e1f61d5d928d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryAdelicPointPrescribedFrameImages.lean#L19-L20

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImages
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_72.hex_d6.Thm_GlobalTheory_Mem_AnisoQuotient_cT_mul
import Theorems.hex_3d.hex_1e.Thm_P2M_GlobalTheory_UnitarySplit_cT_add__9947e56985ad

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
variable {S : Type} [CommRing S] (s : S →+* S)

theorem P2M_GlobalTheory_SphEis_ColImg_cT_add__e1f61d5d928d {a b : Type} (M N : Matrix a b S) : cT s (M + N) = cT s M + cT s N := by sorry

alias «GlobalTheory».«SphEis».«ColImg».«cT_add'» := P2M_GlobalTheory_SphEis_ColImg_cT_add__e1f61d5d928d
