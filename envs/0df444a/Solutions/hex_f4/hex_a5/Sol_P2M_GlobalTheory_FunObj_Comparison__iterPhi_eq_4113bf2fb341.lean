-- Prove2me | solution 1 for P2M_GlobalTheory_FunObj_Comparison__iterPhi_eq_4113bf2fb341
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:16.018553+00:00
-- url     : https://prove2.me/submissions/9f6f9480-a004-4a1d-84bf-cb7061bbd526

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_97.hex_09.Thm_P2M_GlobalTheory_FunObj_Comparison__IsRed_isUnit_det_iff_8abe55aaeb7f
import Theorems.hex_e2.hex_5a.Thm_P2M_GlobalTheory_FunObj_Comparison__topL_a_997e454f757c
import Theorems.hex_8a.hex_d6.Thm_P2M_GlobalTheory_FunObj_Comparison__lowZero_a_678b5a502d8b
import Theorems.hex_be.hex_a5.Thm_P2M_GlobalTheory_FunObj_Comparison__diagonalBlock_det_blockTriangular_0fe9cbded57c
import Theorems.hex_97.hex_c0.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_iter_iff_5df25c51d0d2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_f8.Thm_GlobalTheory_StepData_iter_principal_spec
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {S κ K : Type} [CommRing S] [CommRing κ] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {φ : S →+* κ} {ψ : S →+* K}
variable {r t : ℕ}
variable {j j' a b : ℕ} {ea : Ix (Fin r) (Fin t) j ≃ Fin a} {eb : Ix (Fin r) (Fin t) j' ≃ Fin b}
variable {eb : Ix (Fin r) (Fin t) (j + 1) ≃ Fin b}
variable {μ : ℕ → Kˣ →* ℂˣ} (hμ : ∀ c, IsTame (μ c))
namespace GlobalTheory.FunObj.Comparison₂
theorem _root_.solution (h : IsRed φ ψ) (ha : IsIx ea) (hb : IsIx eb) (hr : r ≤ a) {χ : ℕ → κˣ →* ℂˣ}
    (hχ : ∀ c, c ≤ j → Compat φ ψ (χ (c + 1)) (μ (c + 1))) (N : Matrix (Fin b) (Fin a) S) (h0 : LowZero a (N.map φ))
    {g : GL (Fin a) κ} (hg : TopCond t hr (N.map φ) g) :
    (TypeDatum.principal K (Fin r)).iterPhi (Fin t) μ hμ j ((N.map ψ).submatrix eb ea) =
      (∏ c ∈ Finset.range j, (χ (c + 1) (dBlk (blkOf r t) (c + 1) g) : ℂ)) *
        (χ (j + 1) (Matrix.GeneralLinearGroup.det g) : ℂ)⁻¹ := by
  set M := N.submatrix (fun i => eb (ixSucc _ _ j (.inl i))) ea
  have hy : (topL a (N.map φ)).submatrix ea ea = M.map φ := Matrix.ext (topL_a ha hb (N.map φ))
  obtain ⟨g', h1, h2⟩ := (mem_iter_iff hμ h ha hr M hy).1 ⟨g, hg⟩
  have e1 : ∀ c : Fin j, (dBlk (blkOf r t) (c.val + 1) g : κ) = ((Ix.diagonalBlockOfMatrix M c).map φ).det := fun c => by
    rw [diagonalBlock_det_blockTriangular ha hg.2.1, hg.1, hy]; rfl
  have e2 : ∀ c : Fin j, ∃ d : Kˣ, (d : K) = ((Ix.diagonalBlockOfMatrix M c).map ψ).det := fun c => by
    obtain ⟨d, -, hd⟩ := (h.isUnit_det_iff _).1 (e1 c ▸ Units.isUnit _)
    exact ⟨Matrix.GeneralLinearGroup.det d, congrArg Matrix.det hd⟩
  choose d hd using e2
  rw [TypeDatum.iterPhi, TypeDatum.Phi_of_mem (x := ((N.map ψ).submatrix eb ea).submatrix (ixSucc _ _ j) id) _ _
      ⟨g', h1⟩ h2 ((lowZero_a h ha hb N).1 h0),
    (GlobalTheory.StepData.iter_principal_spec μ hμ j).2 ⟨g', h1⟩ d (fun c => (hd c).trans (by rw [h2]; rfl)), Finset.prod_range, Units.coe_prod,
    Units.val_inv_eq_inv_val, ← (hχ j le_rfl).det M (u := Matrix.GeneralLinearGroup.det g)
      (by rw [← hy, det_submatrix_equiv_self, ← hg.1]; rfl) (congrArg Matrix.det h2)]
  exact congrArg (· * _) (Finset.prod_congr rfl fun c _ => by rw [(hχ c c.2.le).det _ (e1 c) (hd c)])
end GlobalTheory.FunObj.Comparison₂
