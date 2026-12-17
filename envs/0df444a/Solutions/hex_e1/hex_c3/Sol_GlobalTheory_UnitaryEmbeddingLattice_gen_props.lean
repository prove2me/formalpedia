-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingLattice.gen_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:51:06.587912+00:00
-- url     : https://prove2.me/submissions/7fd006e1-9fa0-46c1-8e95-c51165f6f258

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_be.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompSmulLatticeEmbedding
import Theorems.hex_d1.hex_30.Thm_GlobalTheory_UnitaryEmbeddingLattice_phiRow_mul_P
import Theorems.hex_86.hex_c8.Thm_GlobalTheory_UnitaryEmbeddingLattice_finiteAdele_unitaryEmbedding
import Theorems.hex_ad.hex_41.Thm_GlobalTheory_UnitaryEmbeddingLattice_summandEmbedding_inv
import Theorems.hex_44.hex_f0.Thm_GlobalTheory_UnitaryEmbeddingLattice_Q_ex
import Theorems.hex_8d.hex_74.Thm_GlobalTheory_UnitaryEmbeddingLattice_row_ex
import Theorems.hex_f7.hex_70.Thm_GlobalTheory_UnitaryEmbeddingLattice_incl_vec_mem
import Theorems.hex_cd.hex_be.Thm_GlobalTheory_UnitaryEmbeddingLattice_mulVec_mem_of
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_UnitaryEmbeddingLattice_mulVec_incl
import Theorems.hex_44.hex_f3.Thm_GlobalTheory_UnitaryEmbeddingLattice_lat_mem_Q
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f9.hex_36.Thm_GlobalTheory_AdelicLattice_incl_mem_iff
import Theorems.hex_cd.hex_4d.Thm_GlobalTheory_CongStdLoc_mem_hatL_std_iff
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_dc.hex_32.Thm_GlobalTheory_NormSum_AdLattice_incl_mem_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_61.hex_30.Thm_GlobalTheory_UnitaryEmbeddingProperties_qM_mul_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingLattice
variable {D : D7} {Y V : HSp D}
local notation "inc" => Formalism.UG.inclE (F := D.host.F) (E := D.host.E) (Formalism.L2.Herm.Af D.host.F)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.UnitaryEmbeddingLattice
theorem _root_.solution (d : HermitianOrthogonalExtensionData Y V 1 1) (Λ : Lat Y) (x : GA D Y) (y : Fin V.rank → D.host.E)
    (hy : (Lev.finE V (stabilizerEmbedding d x)⁻¹).1 *ᵥ (fun i => y i ⊗ₜ[D.host.F] (1 : Formalism.L2.Herm.Af D.host.F)) ∈
      Formalism.L2.Herm.hatL (F := D.host.F) (d.lat Λ fun _ => 1)) :
    GlobalTheory.UnitaryEmbeddingProperties.qM d *ᵥ y ∈ latAt Λ x ∧ (phiRow d *ᵥ y) 0 ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
  have hQP := GlobalTheory.UnitaryEmbeddingProperties.qM_mul_map inc d
  have hφP : (phiRow d).map inc * (frameMat V Y d.ι).map inc = 0 := by
    rw [← Matrix.map_mul, phiRow_mul_P, Matrix.map_zero _ (map_zero _)]
  have hy' : GlobalTheory.UnitaryEmbeddingProperties.ex ((frameMat V Y d.ι).map inc) ((GlobalTheory.UnitaryEmbeddingProperties.qM d).map inc) (Lev.finE Y x⁻¹).1 *ᵥ
      (fun i => inc (y i)) ∈ Formalism.L2.Herm.hatL (F := D.host.F) (d.lat Λ fun _ => 1) := by
    rw [← finiteAdele_unitaryEmbedding, summandEmbedding_inv]
    exact hy
  constructor
  · have h1 := mulVec_mem_of (GlobalTheory.UnitaryEmbeddingProperties.qM d) _ (Formalism.L2.Herm.hatL (F := D.host.F) Λ)
      (fun v hv => incl_vec_mem (lat_mem_Q d Λ hv).1) _ hy'
    rw [Matrix.mulVec_mulVec, Q_ex _ _ hQP, ← Matrix.mulVec_mulVec, mulVec_incl] at h1
    exact Submodule.subset_span h1
  · have h2 := mulVec_mem_of (phiRow d) _ (Formalism.L2.Herm.hatL (F := D.host.F) (Formalism.L2.Col.stdLat D.host.E 1))
      (fun v hv => by
        rw [GlobalTheory.CongStdLoc.mem_hatL_std_iff]
        intro i
        obtain ⟨o, ho⟩ := (lat_mem_Q d Λ hv).2
        rw [Subsingleton.elim i 0, ← ho]
        exact (GlobalTheory.NormSum.AdLattice.incl_mem_iff _).2 ⟨o, rfl⟩) _ hy'
    rw [Matrix.mulVec_mulVec, row_ex _ _ _ hφP, mulVec_incl] at h2
    obtain ⟨o, ho⟩ := (GlobalTheory.NormSum.AdLattice.incl_mem_iff _).1 ((GlobalTheory.CongStdLoc.mem_hatL_std_iff _).1 h2 0)
    exact Submodule.mem_one.2 ⟨o, ho⟩
end GlobalTheory.UnitaryEmbeddingLattice
