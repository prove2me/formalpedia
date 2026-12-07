-- Prove2me | solution 1 for PositivityTheory.ThKCT.Ker.eich_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:50:46.248774+00:00
-- url     : https://prove2.me/submissions/de460b9e-ec62-4fbd-8919-cdfe4301843e

import Definitions.hex_c8.hex_22.Def_Development_WeilBound_ThetaLifts_SmallCones_KerGeo
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_c5.hex_2a.Def_Development_WeilBound_ThetaLifts_SmallCones_KerUni
import Theorems.hex_66.hex_6c.Thm_PositivityTheory_ThKCT_Ker_eich_alt
import Theorems.hex_c6.hex_df.Thm_PositivityTheory_ThKCT_Ker_eich_y
import Theorems.hex_b3.hex_e1.Thm_PositivityTheory_ThKCT_Ker_eich_i
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9d.hex_e1.Thm_PositivityTheory_Mix_PlaneOK_ext
import Theorems.hex_a6.hex_4d.Thm_PositivityTheory_Mix_bf_smul_l
import Theorems.hex_97.hex_a7.Thm_PositivityTheory_Mix_bf_smul_r
import Theorems.hex_c1.hex_ad.Thm_PositivityTheory_ThKCT_Fr_IsFr_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open GlobalTheory.Doubling (absE)
open Matrix (vecMulVec)
variable {R : Type} [CommRing R] {n k : ℕ} {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {ε : R} {x y : Fin n → R}
  {ι : Matrix (Fin n) (Fin k) R}
variable (h : PlaneOK c J ε x y ι)
include h
namespace PositivityTheory.ThKCT.Ker
theorem _root_.solution (z a) : eich c J ε x (ι *ᵥ z) a * eich c J ε x (ι *ᵥ (-z)) (-a - bf c J (ι *ᵥ z) (ι *ᵥ z)) = 1 := by
  have e : ι *ᵥ (-z) = (-1 : R) • (ι *ᵥ z) := by rw [Matrix.mulVec_neg, neg_one_smul]
  refine h.ext ?_ ?_ fun w => ?_
  · rw [← Matrix.mulVec_mulVec, eich_alt h, eich_alt h, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, eich_y h, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, eich_alt h, eich_y h, eich_i h,
      Matrix.one_mulVec, e, bf_smul_l]
    module
  · rw [← Matrix.mulVec_mulVec, eich_i h, Matrix.mulVec_add, Matrix.mulVec_smul, eich_alt h, eich_i h, Matrix.one_mulVec, e, bf_smul_r,
      map_neg, map_one]
    module
end PositivityTheory.ThKCT.Ker
