-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TwLev.blkDet_HQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:14:55.322742+00:00
-- url     : https://prove2.me/submissions/295378d9-532b-4a00-9381-2e694a275ab2

import Mathlib
import Definitions.hex_f7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RdLevOn
import Definitions.hex_48.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RepresentativeImagePointOfLift
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_03.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedTupleReadingLevelCharacter
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_SeeSaw_TwLev_coarseBlockIndex_eq_twoBlock
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_5d.hex_20.Thm_Formalism_L2_Col_blkDet_val
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev Matrix Formalism.L2.Forms GlobalTheory.SeeSaw.TwLev
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TwLev
variable {κ : Type} [CommRing κ] {n r b : ℕ}
namespace GlobalTheory.SeeSaw.TwLev
theorem _root_.solution (hn : n = r + b) (M : GL (Fin n) κ) (h1 : M ∈ HQ κ n r b) (h2 : M ∈ Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blk2 r)) :
    Formalism.L2.Col.blkDet n κ (coarse r [b]) 1 ⟨M, h1⟩ = Formalism.L2.DIV.blkDet (Formalism.L2.DIV.blk2 r) 1 ⟨M, h2⟩ := by
  apply Units.ext
  rw [Formalism.L2.Col.blkDet_val]
  have : ∀ β : Fin n → ℕ, β = Formalism.L2.DIV.blk2 r → ((M : Matrix (Fin n) (Fin n) κ).toSquareBlock β 1).det =
      ((M : Matrix (Fin n) (Fin n) κ).submatrix (Subtype.val : {a : Fin n // Formalism.L2.DIV.blk2 r a = 1} → Fin n) Subtype.val).det := by
    rintro _ rfl
    rfl
  exact this _ (coarseBlockIndex_eq_twoBlock hn)
end GlobalTheory.SeeSaw.TwLev
