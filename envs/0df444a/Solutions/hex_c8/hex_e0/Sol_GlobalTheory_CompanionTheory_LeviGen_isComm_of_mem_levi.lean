-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.isComm_of_mem_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:38.378869+00:00
-- url     : https://prove2.me/submissions/9eab8cc1-d7bf-4a8e-9ce8-000f7dd5553d

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_CompanionTheory_LeviGen_prX_ind_le
import Theorems.hex_a7.hex_bb.Thm_GlobalTheory_CompanionTheory_LeviGen_cT_sub_mul
import Theorems.hex_9f.hex_af.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_mul_inv
import Theorems.hex_fb.hex_ff.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_inv_mul
import Theorems.hex_1a.hex_85.Thm_GlobalTheory_CompanionTheory_LeviGen_mat_unitary
import Theorems.hex_f1.hex_78.Thm_GlobalTheory_CompanionTheory_LeviGen_adFrame
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_2f.hex_df.Thm_GlobalTheory_CompanionTheory_LeviGen_comm_of_frame
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_UpqTopology_mat_unitary
import Theorems.hex_dc.hex_39.Thm_GlobalTheory_VolPairExists_mat_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open Formalism.UG (cT)
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}
  (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
include h hJ hW
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution {T : Finset (Fin r)} {g : GAd σ J} (hg : g ∈ levi σ J X Y T) {j : Fin r} (hj : j ∈ T) :
    IsComm (sigR (AF F) σ) (adMat F J) (adMat F X) (adMat F Y) (matHom _ σ J g).1 (ind {i | i ≤ j}) := by
  obtain ⟨fxx, fyy, fxy, fyx, fJ⟩ := adFrame h hJ hW
  have hm := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg j) hj
  obtain ⟨⟨B, -, eB⟩, ⟨C, -, eC⟩⟩ := Subgroup.mem_inf.1 hm
  have inj := Fin.castLE_injective j.2
  have h1 : cT (sigR (AF F) σ) ((adMat F Y).submatrix id (Fin.castLE j.2)) * adMat F J *
      (adMat F X).submatrix id (Fin.castLE j.2) = 1 := by rw [cT_sub_mul, fyx, Matrix.submatrix_one _ inj]
  have h2 : cT (sigR (AF F) σ) ((adMat F X).submatrix id (Fin.castLE j.2)) * adMat F J *
      (adMat F Y).submatrix id (Fin.castLE j.2) = 1 := by rw [cT_sub_mul, fxy, Matrix.submatrix_one _ inj]
  refine ⟨?_, ?_⟩
  · rw [prX_ind_le]
    exact comm_of_frame h1 (mat_unitary g) (mat_mul_inv g) (mat_inv_mul g) eB eC
  · change _ * prX _ _ (adMat F Y) (adMat F X) _ = prX _ _ (adMat F Y) (adMat F X) _ * _
    rw [prX_ind_le]
    exact comm_of_frame h2 (mat_unitary g) (mat_mul_inv g) (mat_inv_mul g) eC eB
end GlobalTheory.CompanionTheory.LeviGen
