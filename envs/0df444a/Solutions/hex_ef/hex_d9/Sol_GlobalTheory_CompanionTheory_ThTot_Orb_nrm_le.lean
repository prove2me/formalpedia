-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.Orb.nrm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:18:30.950152+00:00
-- url     : https://prove2.me/submissions/948dc567-bb61-45bb-bebc-831c340ef6e4

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_64.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceConjTransposeMulSelf
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_d0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbitMajorant
import Theorems.hex_87.hex_d2.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_compAt_mm
import Theorems.hex_f1.hex_7b.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_mm_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b1.hex_a6.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_fro_mul
import Theorems.hex_d0.hex_1b.Thm_GlobalTheory_CompanionTheory_ThTot_Orb_fro_nonneg
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn GlobalTheory.CompanionTheory.ThTot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.Orb
variable {D : D7}
namespace GlobalTheory.CompanionTheory.ThTot.Orb
theorem _root_.solution {n : ℕ} (θ : InfFam D) (l : D.what₂.Tau → ℝ) (S : ℝ) (a : GL (Fin n) (AE D))
    (hS : ∀ τ, fro (compAt θ τ (a⁻¹).1) ≤ S) (y : Mx D (V1 D).rank n) :
    nrm l (fun τ => compAt θ τ y) ≤ S * nrm l (fun τ => compAt θ τ (mm y a.1)) := by
  unfold nrm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun τ _ => ?_
  have hy' : y = mm (mm y a.1) (a⁻¹).1 := (mm_inv y a).symm
  have h1 : fro (compAt θ τ y) ≤ fro (compAt θ τ (mm y a.1)) * S := by
    conv_lhs => rw [hy', compAt_mm]
    exact (fro_mul _ _).trans (mul_le_mul_of_nonneg_left (hS τ) (fro_nonneg _))
  calc |l τ| * fro (compAt θ τ y) ≤ |l τ| * (fro (compAt θ τ (mm y a.1)) * S) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = S * (|l τ| * fro (compAt θ τ (mm y a.1))) := by ring
end GlobalTheory.CompanionTheory.ThTot.Orb
