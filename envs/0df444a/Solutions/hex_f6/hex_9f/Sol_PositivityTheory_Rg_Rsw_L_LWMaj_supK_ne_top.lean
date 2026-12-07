-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.supK_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:31:07.49219+00:00
-- url     : https://prove2.me/submissions/f7e3afd3-eb67-4e7f-9712-aa4b1db12f3f

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLaws
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuous
import Definitions.hex_91.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajC
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_5c.hex_b8.Thm_GlobalTheory_OrientedHeis_theta_norm_periodic
import Theorems.hex_85.hex_d6.Thm_GlobalTheory_Unf_jointCont_all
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
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (hom : IsWeilDatumO ψ S T χS χT om) {K : Set (GA D S × GA D T)}
    (hK : IsCompact K) {F : WO S T → ℂ} (hF : IsThetaFunO ψ S T F) : supK om K F ≠ ⊤ := by
  obtain ⟨-, -, -, -, -, K₀, hK₀, hc⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have hcont : Continuous fun p : (GA D S × GA D T) × WO S T => om p.1 F p.2 :=
    GlobalTheory.Unf.jointCont_all D ψ S T χS χT om hom F hF
  obtain ⟨M, hM⟩ := (hK.prod hK₀).exists_bound_of_continuousOn hcont.continuousOn
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M)) ?_
  refine iSup₂_le fun x hx => iSup_le fun w => ?_
  obtain ⟨γ, hγ, h⟩ := hc w
  rw [← ofReal_norm, ← theta_norm_periodic hψ (hom.om_pres x F hF) γ hγ w]
  exact ENNReal.ofReal_le_ofReal (hM (x, γ + w) (Set.mk_mem_prod hx h))
end PositivityTheory.Rg.Rsw.L.LWMaj
