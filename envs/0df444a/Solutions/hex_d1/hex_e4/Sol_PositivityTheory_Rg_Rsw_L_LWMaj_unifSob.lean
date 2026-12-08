-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.unifSob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:31:36.712667+00:00
-- url     : https://prove2.me/submissions/d2b8165f-356e-4c99-bd63-f5f6fe451351

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLaws
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuous
import Definitions.hex_91.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajC
import Theorems.hex_f6.hex_9f.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_supK_ne_top
import Theorems.hex_bc.hex_17.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_word_om_sup_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_e1.hex_e1.Thm_GlobalTheory_Size_theta_word
import Theorems.hex_91.hex_b2.Thm_GlobalTheory_Size_wordSum_ne_top_iff
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_28.hex_1e.Thm_GlobalTheory_ThetaDens_WeilCompact_continuous_dirSize
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open GlobalTheory.Size GlobalTheory.OrientedHeis GlobalTheory.ThetaDens.WeilCompact
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {θ : InfFam D} (hθ : IsInfFam θ) {S T : HSp D}
    {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hom : IsWeilDatumO ψ S T χS χT om)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) (C : Set (GA D S)) (hC : IsCompact C) (N : ℕ) :
    ∃ B : ℝ≥0, ∀ g ∈ C, GlobalTheory.Unf.supSob ψ θ N (om (g, 1) f) ≤ B := by
  set K : Set (GA D S × GA D T) := C ×ˢ {1} with hKdef
  have hK : IsCompact K := hC.prod isCompact_singleton
  obtain ⟨B0, hB0⟩ := hK.bddAbove_image (continuous_dirSize hθ S T).continuousOn
  have hB : ∀ x ∈ K, dirSize θ S T x ≤ (B0.toNNReal : ℝ) := fun x hx =>
    (hB0 ⟨x, hx, rfl⟩).trans (Real.le_coe_toNNReal B0)
  choose Cw hCw using word_om_sup_le hom hθ (K := K) _ hB
  have hfin : ∀ k, wordSum (heisDer ψ θ) (supK om K) k f ≠ ⊤ := fun k =>
    wordSum_ne_top_iff.2 fun l _ => supK_ne_top hψ hom hK (theta_word hψ hθ l hf)
  set B' : ℝ≥0∞ := ∑ k ∈ Finset.range (N + 1), ∑ _a : Fin k → D.what₂.Tau × Fin T.rank × Fin S.rank × Bool,
    (Cw k : ℝ≥0∞) * wordSum (heisDer ψ θ) (supK om K) k f with hB'
  have hB'fin : B' ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => ENNReal.sum_ne_top.2 fun _ _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin k)
  refine ⟨B'.toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal hB'fin]
  show wordSum (heisDer ψ θ) (fun φ : WO S T → ℂ => ⨆ w, ‖φ w‖ₑ) N (om (g, 1) f) ≤ B'
  unfold wordSum
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => ?_
  exact hCw k _ List.length_ofFn (g, 1) (Set.mk_mem_prod hg rfl) f hf
end PositivityTheory.Rg.Rsw.L.LWMaj
