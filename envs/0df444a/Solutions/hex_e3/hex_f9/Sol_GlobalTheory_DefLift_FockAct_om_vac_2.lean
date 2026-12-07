-- Prove2me | solution 2 for GlobalTheory.DefLift.FockAct.om_vac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:40.900036+00:00
-- url     : https://prove2.me/submissions/79698795-ea7f-489a-beba-c5ee85b854a0

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_2b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOMulSource
import Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactActsOnRealVacuaByDetPowers
import Definitions.hex_98.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryRealPointsActFockSubstitution
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_9e.hex_36.Thm_GlobalTheory_PlaceModel_isSelfDualC_latFrame
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_0c.hex_dd.Thm_GlobalTheory_VacUnique_vacUniqueO
import Theorems.hex_73.hex_55.Thm_GlobalTheory_VacuumChar_actO_fin
import Theorems.hex_b3.hex_50.Thm_GlobalTheory_VacuumChar_mem_span
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory GlobalTheory.DefLift GlobalTheory.Chain
open scoped ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefLift GlobalTheory.DefLift.FockAct
open GlobalTheory.AdTh.SourceBasis GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D}
namespace GlobalTheory.DefLift.FockAct
theorem _root_.solution {χS χT : (AE D)ˣ →* Circle} {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
    (hω : IsWeilDatumO ψ V W χS χT ω) (hθ : IsInfFam θ) (kV : V.SigOK) (kW : W.SigOK)
    {sS : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ} {sT : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ}
    (hS : ∀ τ, IsCartanInv (gramAt D V τ) (sS τ)) (hT : ∀ τ, IsCartanInv (gramAt D W τ) (sT τ))
    {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f)
    (hv : ∀ τ, IsFockVacAt (heisO ψ V W) θ τ (cplxO (sS τ) (sT τ)) f) {g : GA D V} (hg : g ∈ GinfC V)
    {h : GA D W} (hh : h ∈ GinfC W)
    (cS : ∀ τ, sS τ * compAt θ τ (Formalism.L2.Theta.mt V g) = compAt θ τ (Formalism.L2.Theta.mt V g) * sS τ)
    (cT : ∀ τ, sT τ * compAt θ τ (Formalism.L2.Theta.mt W h) = compAt θ τ (Formalism.L2.Theta.mt W h) * sT τ) :
    ∃ c : ℂ, ω (g, h) f = c • f := by
  have dS := GlobalTheory.PlaceModel.isSelfDualC_latFrame V
  have dT := GlobalTheory.PlaceModel.isSelfDualC_latFrame W
  obtain ⟨f₀, h₀⟩ := GlobalTheory.VacuumO.vacExists D ψ θ hω.std hθ V W sS sT kV kW hS hT _ _ dS dT
  have h1 := GlobalTheory.WeilVacMove.isVacO_om D ψ θ V W χS χT ω hω hθ sS sS sT sT _ _ _ _ g h cS cT
    (fun u => ⟨fun hu => ⟨u, hu, (GlobalTheory.VacuumChar.actO_fin hg hh (GlobalTheory.SplitScalar.latO_fin hu)).symm⟩,
      fun ⟨u₀, hu, e⟩ => by rwa [e, GlobalTheory.VacuumChar.actO_fin hg hh (GlobalTheory.SplitScalar.latO_fin hu)]⟩) f₀ h₀
  obtain ⟨c, -, e⟩ := GlobalTheory.VacUnique.vacUniqueO D ψ θ hω.std hθ V W sS sT kV kW hS hT _ _ dS dT f₀ _ h₀ h1
  refine ⟨c, ?_⟩
  have hs := GlobalTheory.VacuumChar.mem_span kV kW hS hT dS dT h₀ (f := f) ⟨hf, hv⟩
  clear hf hv
  induction hs using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    show ω (g, h) (heisO ψ V W x f₀) = c • heisO ψ V W x f₀
    rw [hω.om_heis g h _ _ h₀.2.theta, GlobalTheory.VacuumChar.actO_fin hg hh x.2, e, GlobalTheory.SplitScalar.heisO_smul]
  | zero => rw [map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul r a _ ha => rw [map_smul, ha, smul_comm]
end GlobalTheory.DefLift.FockAct
