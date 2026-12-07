-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.exists_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:59.163403+00:00
-- url     : https://prove2.me/submissions/8a86bf0e-b6d0-49ea-95f5-df3b60992cdf

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_f2.hex_b8.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_block_mul_ind_block
import Theorems.hex_2b.hex_7a.Thm_GlobalTheory_CompanionTheory_LeviGen_prj_add
import Theorems.hex_ba.hex_ba.Thm_GlobalTheory_CompanionTheory_LeviGen_prj_zero
import Theorems.hex_ed.hex_95.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_zero
import Theorems.hex_f1.hex_78.Thm_GlobalTheory_CompanionTheory_LeviGen_adFrame
import Theorems.hex_bb.hex_b9.Thm_GlobalTheory_CompanionTheory_LeviGen_exists_glPart
import Theorems.hex_59.hex_8e.Thm_GlobalTheory_CompanionTheory_LeviGen_isComm_sum
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_fe.hex_7b.Thm_GlobalTheory_CompanionTheory_LeviGen_IsComm_comm_prj
import Theorems.hex_36.hex_f8.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_add
import Theorems.hex_3d.hex_92.Thm_GlobalTheory_CompanionTheory_LeviGen_prj_mul_prj
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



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
variable (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
include h hJ hW
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution {T : Finset (Fin r)} {g : GAd σ J} (hg : g ∈ levi σ J X Y T) {S : Finset (Fin r)} (hS : S ⊆ T) :
    ∃ m ∈ ⨆ i, part σ J X Y T i, (matHom _ σ J m).1 =
      onPart (prj (sigR (AF F) σ) (adMat F J) (adMat F X) (adMat F Y) (∑ k ∈ S, ind (block T k))) (matHom _ σ J g).1 := by
  obtain ⟨fxx, fyy, fxy, fyx, fJ⟩ := adFrame h hJ hW
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_mem _, ?_⟩
    rw [Finset.sum_empty, prj_zero, onPart_zero, map_one, Units.val_one]
  | insert a S ha ih =>
    have haT := hS (Finset.mem_insert_self a S)
    have hST := (Finset.subset_insert a S).trans hS
    obtain ⟨m, hm, em⟩ := ih hST
    obtain ⟨ma, hma, ema⟩ := exists_glPart h hJ hW hg haT
    have hle : part σ J X Y T (some (⟨a, haT⟩ : {k // k ∈ T})) ≤ ⨆ i, part σ J X Y T i := le_iSup _ _
    refine ⟨ma * m, mul_mem (hle hma) hm, ?_⟩
    have h0 := prj_mul_prj (s := sigR (AF F) σ) (J := adMat F J) fxx fyy fxy fyx (ind (block T a)) (∑ k ∈ S, ind (block T k))
    have hz : (ind (block T a) : Fin r → AF F ⊗[F] E) * ∑ k ∈ S, ind (block T k) = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun k hk => ind_block_mul_ind_block T haT (hST hk) (fun e => ha (e ▸ hk))
    rw [hz, prj_zero] at h0
    rw [map_mul, Units.val_mul, ema, em, onPart_add h0 (isComm_sum h hJ hW hg hST).comm_prj, ← prj_add,
      Finset.sum_insert ha]
end GlobalTheory.CompanionTheory.LeviGen
