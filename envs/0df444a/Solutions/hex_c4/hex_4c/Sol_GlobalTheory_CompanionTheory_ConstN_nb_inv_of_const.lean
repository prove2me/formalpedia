-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConstN.nb_inv_of_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:20:57.894312+00:00
-- url     : https://prove2.me/submissions/c3bbe78c-80bd-46f5-ae46-c6bc5b86b62d

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_00.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvarianceOfConstantFourierCoefficient
import Theorems.hex_b0.hex_90.Thm_GlobalTheory_CompanionTheory_ConstN_setIntegral_add_right
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_25.hex_3a.Thm_GlobalTheory_CompanionTheory_FourierN_discrete_ratHerm
import Theorems.hex_57.hex_8d.Thm_GlobalTheory_CompanionTheory_FourierN_halfTr_zero
import Theorems.hex_29.hex_f6.Thm_GlobalTheory_CompanionTheory_FourierN_nb_add
import Theorems.hex_bc.hex_98.Thm_GlobalTheory_CompanionTheory_FourierN_nb_rat
import Theorems.hex_18.hex_40.Thm_GlobalTheory_FJZero_setIntegral_add_right
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_HeisOrtho_setIntegral_add_right
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_TowerResNonzero_lattice_ratMx
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConstN
open GlobalTheory.CompanionTheory.FourierN
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.ConstN
theorem _root_.solution (D : D7) (p : ℕ) (ψ : AddChar (AF D.host.F) ℂ) (nb : hermA D p → G D p)
    (lam : Measure (hermA D p)) (𝓖 : Set (hermA D p)) (hC : CoefData (D := D) (n := p) nb lam 𝓖)
    (F : G D p → ℂ) (_hF : Continuous F) (hinv : LeftInv (GF D p) F) (β : HermE D p) (hβ : β.1 = 0)
    (hfc : ∀ g, fc ψ lam 𝓖 nb F β g = F g) (b : hermA D p) (g : G D p) : F (nb b * g) = F g := by
  obtain ⟨hnb, hlam, hFD, -⟩ := hC
  obtain ⟨i1, i2, i3, i4, -, -⟩ := GlobalTheory.TowerResNonzero.lattice_ratMx D p p
  haveI : BorelSpace (Mx D p p) := ⟨rfl⟩
  haveI : BorelSpace (hermA D p) := Subtype.borelSpace _
  haveI : SecondCountableTopology (hermA D p) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : DiscreteTopology (ratHerm D p) := discrete_ratHerm
  haveI : Countable (ratHerm D p) := countable_of_Lindelof_of_discrete
  have hone : ∀ h : G D p, fc ψ lam 𝓖 nb F β h = ∫ x in 𝓖, F (nb x * h) ∂lam := by
    intro h
    refine integral_congr_ae (.of_forall fun x => ?_)
    have e : (HMul.hMul (β.1.map (incA D)) x.1 : Mx D p p) = 0 := by
      rw [hβ, Matrix.map_zero _ (map_zero _)]
      exact Matrix.zero_mul _
    show F (nb x * h) * ψ (-halfTr (Matrix.trace (HMul.hMul (β.1.map (incA D)) x.1 : Mx D p p))) = F (nb x * h)
    rw [e, Matrix.trace_zero, halfTr_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  have hper : ∀ γ ∈ ratHerm D p, ∀ x : hermA D p, F (nb (γ + x) * g) = F (nb x * g) := by
    intro γ hγ x
    rw [nb_add hnb, mul_assoc]
    exact hinv _ (nb_rat hnb γ hγ) _
  have e1 : F g = ∫ x in 𝓖, F (nb x * g) ∂lam := (hfc g).symm.trans (hone g)
  have e2 : F (nb b * g) = ∫ x in 𝓖, F (nb (x + b) * g) ∂lam := by
    refine (hfc _).symm.trans ((hone _).trans (integral_congr_ae (.of_forall fun x => ?_)))
    show F (nb x * (nb b * g)) = F (nb (x + b) * g)
    rw [nb_add hnb, mul_assoc]
  rw [e2, e1]
  exact setIntegral_add_right (ratHerm D p) lam hFD (fun y => F (nb y * g)) hper b
end GlobalTheory.CompanionTheory.ConstN
