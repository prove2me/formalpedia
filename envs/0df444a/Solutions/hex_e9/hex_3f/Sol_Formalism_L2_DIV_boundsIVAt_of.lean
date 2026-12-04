-- Prove2me | solution 1 for Formalism.L2.DIV.boundsIVAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:38:20.476922+00:00
-- url     : https://prove2.me/submissions/e6e7c75f-afe7-4ab5-a89d-2c06c867f45a

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_09.hex_b7.Thm_Formalism_L2_DIV_BlockDat_lf_l_proj
import Theorems.hex_35.hex_44.Thm_Formalism_L2_DIV_BlockDat_lf_lE_form
import Theorems.hex_14.hex_07.Thm_Formalism_L2_DIV_BlockDat_lf_cut_nab
import Theorems.hex_21.hex_b7.Thm_Formalism_L2_DIV_BlockDat_lf_cut_del
import Theorems.hex_bc.hex_b9.Thm_Formalism_L2_DIV_lf_exists_unif
import Theorems.hex_38.hex_78.Thm_Formalism_L2_DIV_BlockDat_lf_lvlH_pos
import Theorems.hex_9c.hex_3d.Thm_Formalism_L2_DIV_BlockDat_lf_exp_incl
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_91.hex_31.Thm_Formalism_DivisionValues_bounds_fourth_class_fixed
import Theorems.hex_0e.hex_6a.Thm_Formalism_DivisionValues_orthogonal_projection_exists
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_55.Thm_Formalism_L2_DIV_BlockDat_nab_lat
import Theorems.hex_85.hex_bd.Thm_Formalism_L2_DIV_CSD_DGam_pos
import Theorems.hex_a8.hex_de.Thm_Formalism_L2_DIV_CSD_wt_dvd_DGam
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_64.hex_10.Thm_Formalism_L2_DIV_level_class_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
namespace Formalism.L2.DIV
theorem _root_.solution (hE : ExpWSpec) : BoundsIVAt := by
  intro K _ _ _ G _ _ Pl0 B ℓ Z v0 s h w
  obtain ⟨ϖ, hϖ, -, hv⟩ := lf_exists_unif w
  obtain ⟨hH, hdet, -⟩ := orthogonal_projection_exists K v0 h.conj _ 0 (B.S.lvlH B.r ℓ.P ℓ.ψ) (BlockDat.lf_lvlH_pos h v0) 0
    (by intro x y _; exact Subsingleton.elim _ _)
  obtain ⟨hinj, hCS, hnab, hdel⟩ := level_class_sum K B.S G B.r ℓ.P ℓ.ψ
  have hJ : ∀ z ∈ cutLat (B.lE ℓ Z) (valLatF (B.S.lvlI B.r ℓ.P ℓ.ψ) B.S.Nab),
      (ϖ ^ B.JexpW ℓ Z w) • z ∈
        Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (cutLat (B.lE ℓ Z) (valLatF (B.S.lvlI B.r ℓ.P ℓ.ψ) B.S.Del)) := by
    rw [← hnab, ← hdel, BlockDat.lf_cut_nab (Z := Z) h, BlockDat.lf_cut_del (Z := Z) h]
    exact BlockDat.lf_exp_incl hE h w ϖ hϖ
  have key := (bounds_fourth_class_fixed K _ _ (B.S.lvlH B.r ℓ.P ℓ.ψ) hH hdet (B.lE ℓ Z) (B.lPr ℓ Z) (BlockDat.lf_l_proj (Z := Z) h)
    B.S.Cl B.S.V B.S.pair (B.S.lvlI B.r ℓ.P ℓ.ψ) (fun c => Nat.card ℓ.P * B.S.wt c) hinj
    (fun c => Nat.mul_pos Nat.card_pos (B.S.wt_pos c)) hCS B.S.Nab B.S.Del h.ok.good.nab_lat s h.ok.good.s_pos
    h.ok.good.del_dual (B.DG ℓ) (Nat.mul_pos Nat.card_pos B.S.DGam_pos)
    (fun c => Nat.mul_dvd_mul_left _ (B.S.wt_dvd_DGam c)) w ϖ (B.JexpW ℓ Z w) hv hJ).2
  rw [← hnab, BlockDat.lf_cut_nab (Z := Z) h, BlockDat.lf_lE_form (Z := Z) h] at key
  exact key
end Formalism.L2.DIV
