-- Prove2me | solution 1 for GlobalTheory.SiegelWeilMiddle.Model.all_hypotheses_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:00:43.108984+00:00
-- url     : https://prove2.me/submissions/1236e7aa-9532-4cef-916c-9d429ec036cb

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
import Definitions.hex_cc.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumOfSplittingCharacters
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledCartanInvolutionCommuteMaximalCompact
import Definitions.hex_d0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdelicMajorantFrameForCartanInvolutions
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_ef.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_BoundedCommutantVacua
import Definitions.hex_09.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AllHypothesesInhabited_2cb8bcb89ae81f05
import Theorems.hex_9d.hex_49.Thm_GlobalTheory_SiegelWeilMiddle_Model_weilPair
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cd.hex_a0.Thm_GlobalTheory_Core_Rk_IP_Cartan_cartan_dbl
import Theorems.hex_b2.hex_8d.Thm_GlobalTheory_Core_Rk_IP_hasIwasawa_Khat
import Theorems.hex_d8.hex_38.Thm_GlobalTheory_Core_Rk_MajFrame_exists_maj_cart
import Theorems.hex_70.hex_8d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BoundedCommutantVacua_exists_isVac_ne_zero
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_Mem_ThetaNonzero_exists_isCartanInv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_SiegelFormula_Model_data_exist
import Theorems.hex_2d.hex_1c.Thm_GlobalTheory_SmoothAutCheck_gramAt_herm
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_SmoothAutCheck_gramAt_unit
import Theorems.hex_72.hex_f5.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_herm
import Theorems.hex_13.hex_c6.Thm_GlobalTheory_SmoothForms_RealPts_gramAt_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero GlobalTheory.ThetaMean GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelWeilMiddle GlobalTheory.SiegelWeilMiddle.Model
variable {D : D7}
namespace GlobalTheory.SiegelWeilMiddle.Model
theorem _root_.solution (D : D7) (A B : HSp D) :
    ∃ (ψ : AddChar (AF D.host.F) ℂ) (χB : (AE D)ˣ →* Circle)
      (ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (a : GL (Fin A.rank) (AE D))
      (θ : InfFam D) (sS : GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift.RealMat (dblSp A)) (sB : GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift.RealMat B)
      (μ : Measure (WO A B)) (𝓨 : Set (WO A B)) (ν : Measure (GA D B)) (f : WO (dblSp A) B → ℂ),
      IsWeilDatumO ψ (dblSp A) B 1 χB ω ∧ IsMaj A a ∧ HasIwasawa D.sp.cm.sig (dblSp A).gram (Khat A a) ∧ IsInfFam θ ∧
        (∀ τ, IsCartanInv (gramAt D (dblSp A) τ) (sS τ)) ∧ (∀ τ, IsCartanInv (gramAt D B τ) (sB τ)) ∧
        (∀ k ∈ Khat A a, ∀ τ, compAt θ τ (Formalism.L2.Theta.mt (dblSp A) k) * sS τ =
          sS τ * compAt θ τ (Formalism.L2.Theta.mt (dblSp A) k)) ∧
        IsCovolOne (ratL B A) μ 𝓨 ∧ ν.IsHaarMeasure ∧ GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift.IsFockVec ψ θ (dblSp A) B sS sB f ∧ f ≠ 0 := by
  obtain ⟨m, ψ, χ, ω, -, μ, 𝓨, hm, hω, -, -, hμ⟩ := data_exist weilPair A B
  obtain ⟨θ, hθ⟩ := hω.std.2.1
  have hc : ∀ (V : HSp D) τ, ∃ s, IsCartanInv (gramAt D V τ) s := fun V τ =>
    GlobalTheory.Mem.ThetaNonzero.exists_isCartanInv (GlobalTheory.SmoothForms.RealPts.gramAt_herm V τ)
      (GlobalTheory.SmoothForms.RealPts.gramAt_unit V τ)
  choose s hs using hc
  obtain ⟨a, ha, hfr⟩ := GlobalTheory.Core.Rk.MajFrame.exists_maj_cart D θ A (s A) hθ (hs A)
  obtain ⟨h1, h2⟩ := GlobalTheory.Core.Rk.IP.Cartan.cartan_dbl D θ A (s A) a hθ (hs A) hfr
  obtain ⟨f, hf, f0⟩ := GlobalTheory.IndefiniteRowSideFullHecke.BoundedCommutantVacua.exists_isVac_ne_zero hω.std hθ h1 (hs B)
  refine ⟨ψ, χ, ω, a, θ, _, s B, μ, 𝓨, m, f, hω, ha, GlobalTheory.Core.Rk.IP.hasIwasawa_Khat D A a ha, hθ, h1, hs B, h2, hμ, hm,
    ⟨hf.1, 1, fun l hl => ?_⟩, f0⟩
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hl
  exact hf.2 p.1 p.2
end GlobalTheory.SiegelWeilMiddle.Model
