-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.nbTau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:27:28.610481+00:00
-- url     : https://prove2.me/submissions/e86b44c7-db42-458b-9c46-1e2ef2c282ac

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_a8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PlaceFacts
import Theorems.hex_8d.hex_bb.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_compAt_eq_psiT
import Theorems.hex_7f.hex_84.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_mat_inj
import Theorems.hex_67.hex_ba.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_upper_right_entry_block_matrix
import Theorems.hex_ab.hex_08.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_bOf_map
import Theorems.hex_26.hex_c0.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_block_matrix_map
import Theorems.hex_b5.hex_a3.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_block_matrix_one
import Theorems.hex_b8.hex_3b.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_reidx_nU
import Theorems.hex_dd.hex_48.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_herm_conjTranspose
import Theorems.hex_67.hex_84.Thm_P2M_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_cT_map_psiT__eccccf34088a
import Theorems.hex_0a.hex_54.Thm_PositivityTheory_Rg_Sw_Glob_PlaceFactsH_nb_mul_comm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
variable {D : D7} {n : ℕ}
open PlaceFactsH
open PlaceFactsH
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) {τ : D.what₂.Tau} {ι : GR n →* G D n} (hι : IsPlaceEmb θ τ ι)
    (nb : hermA D n → G D n) (hnb : PositivityTheory.PfSWUS.IsNMap nb) (nb' : (Fin n → Fin n → ℝ) → GR n)
    (hnb' : ∀ x, mR (nb' x) = nU (herm x)) (x : Fin n → Fin n → ℝ) :
    ∃ b : hermA D n, ι (nb' x) = nb b ∧ b.1.map (finPart D) = 0 ∧ compAt θ τ b.1 = herm x ∧
      (∀ τ', τ' ≠ τ → compAt θ τ' b.1 = 0) ∧ ∀ b' : hermA D n, nb b' * ι (nb' x) = ι (nb' x) * nb b' := by
  classical
  obtain ⟨-, hι'⟩ := hι
  obtain ⟨h1y, h2y, h3y⟩ := hι' (nb' x)
  obtain ⟨β, hβ⟩ : ∃ β : Mx D n n, β = bOf (mat (ι (nb' x))) := ⟨_, rfl⟩
  have hψβ : ∀ τ', β.map (Formalism.IndefR.Eqv.psiT D τ') = if τ' = τ then herm x else 0 := by
    intro τ'
    rw [hβ, ← bOf_map, ← compAt_eq_psiT hθ]
    split_ifs with ht
    · subst ht
      rw [h1y, hnb', reidx_nU, upper_right_entry_block_matrix]
    · rw [h2y τ' ht, ← block_matrix_one, upper_right_entry_block_matrix]
  have hfβ : β.map (Formalism.L2.Theta.finPart D) = 0 := by
    rw [hβ, ← bOf_map, h3y, ← block_matrix_one, upper_right_entry_block_matrix]
  have hmat : mat (ι (nb' x)) = blk4 1 β 0 1 := by
    apply Formalism.IndefR.Eqv.mat_ext
    · intro τ'
      rw [block_matrix_map, hψβ τ', ← compAt_eq_psiT hθ, Matrix.map_zero _ (map_zero _),
        Matrix.map_one _ (map_zero _) (map_one _)]
      split_ifs with ht
      · subst ht
        rw [h1y, hnb', reidx_nU]
      · rw [h2y τ' ht, block_matrix_one]
    · rw [block_matrix_map, hfβ, h3y, Matrix.map_zero _ (map_zero _), Matrix.map_one _ (map_zero _) (map_one _),
        block_matrix_one]
  have hherm : GlobalTheory.MixModel.adj β = β := by
    apply Formalism.IndefR.Eqv.mat_ext
    · intro τ'
      rw [show GlobalTheory.MixModel.adj β = Formalism.UG.cT (sigR (AF D.host.F) D.sp.cm.sig) β from rfl, cT_map_psiT',
        hψβ τ']
      split_ifs
      · exact herm_conjTranspose x
      · exact Matrix.conjTranspose_zero
    · rw [hfβ]
      ext i j
      change Formalism.L2.Theta.finPart D (Formalism.L2.Theta.cA D (β j i)) = 0
      have h0 : Formalism.L2.Theta.finPart D (β j i) = 0 := congrFun (congrFun hfβ j) i
      exact (Formalism.IndefR.Eqv.finPart_sigR D (β j i)).trans (by rw [h0, map_zero])
  have e : ι (nb' x) = nb ⟨β, hherm⟩ := by
    apply mat_inj
    rw [hmat, hnb ⟨β, hherm⟩]
  refine ⟨⟨β, hherm⟩, e, hfβ, ?_, ?_, ?_⟩
  · show compAt θ τ β = herm x
    rw [compAt_eq_psiT hθ, hψβ τ, if_pos rfl]
  · intro τ' ht
    show compAt θ τ' β = 0
    rw [compAt_eq_psiT hθ, hψβ τ', if_neg ht]
  · intro b'
    rw [e, nb_mul_comm nb hnb]
end PositivityTheory.Rg.Sw.Glob
