-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_hT_col_4bd8d94ee6c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:38.26607+00:00
-- url     : https://prove2.me/submissions/8f3638f6-4ea4-4517-b0bb-1ebdceb247ac

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Theorems.hex_09.hex_a9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_repr_symm_ee01c8a9e991
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_59.hex_b3.Thm_Formalism_L2_Fam_ThC_embU
import Theorems.hex_4b.hex_12.Thm_Formalism_L2_Fam_ThC_frame_rel
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_Fam_ThC_perp_rel
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb
open Formalism.L2.Fam.ThC (colM colM_vec frameMat_eq frame_rel perp_rel prM coM embU)
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY ind)
open Formalism.UG (cT)
variable {D : D7}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb
theorem _root_.solution (V : HSp D) {m : ℕ} (C : Matrix (Fin V.rank) (Fin m) D.host.E) (c : Fin V.rank → D.host.E) (i : Fin m) :
    V.hT (V.frame.equivFun.symm fun j => C j i) (V.frame.equivFun.symm c) =
      ((cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram) *ᵥ c) i := by
  have h := colM_vec V (fun i => V.frame.equivFun.symm fun j => C j i) (V.frame.equivFun.symm c) i
  have e : colM V (fun i => V.frame.equivFun.symm fun j => C j i) = C :=
    Matrix.ext fun a b => congrFun (repr_symm V fun j => C j b) a
  rw [e, repr_symm] at h
  exact h.symm
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb
