-- Prove2me | solution 1 for GlobalTheory.PlaceDatum.exists_nsmul_mem_latO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:59.052498+00:00
-- url     : https://prove2.me/submissions/fef2aba6-79cf-4ecd-998a-a2dfee35c15c

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_c6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_cf.hex_b5.Thm_GlobalTheory_PlaceDatum_mul_pair_one
import Theorems.hex_34.hex_5a.Thm_GlobalTheory_LatVacFull_latRat_full
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceDatum
open GlobalTheory.PlaceModel
variable {D : D7}
variable {S T : HSp D}
variable {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.PlaceDatum
theorem _root_.solution (hS : Submodule.IsLattice D.host.E ΛS) (hT : Submodule.IsLattice D.host.E ΛT) :
    ∃ K : ℕ, 0 < K ∧ ∀ t : WO S T, t.map (infPart D) = 0 →
      (∀ i j, toEAf D (t i j) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) →
      K • t ∈ latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E)) (fun _ => True) := by
  classical
  choose N hN h using fun p : Fin T.rank × Fin S.rank =>
    GlobalTheory.LatVacFull.latRat_full D S T ΛS ΛT hS hT (Matrix.single p.1 p.2 1)
  refine ⟨∏ p, N p, Finset.prod_pos fun p _ => hN p, fun t ht hi => ?_⟩
  rw [Matrix.matrix_eq_sum_single t, ← Finset.sum_product', ← Finset.sum_nsmul]
  refine sum_mem fun p _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), mul_nsmul']
  refine nsmul_mem ?_ _
  convert GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ _ (finPart_mem_of_toEAf (hi p.1 p.2)) _
    (GlobalTheory.LatVac.finTens_mem_latO (GlobalTheory.LatVac.one_mem_intAf _) (h p)) using 1
  ext i j
  change N p • Matrix.single p.1 p.2 (t p.1 p.2) i j =
    t p.1 p.2 * (pairA D.host.F 0 1 ⊗ₜ[D.host.F] (N p • Matrix.single p.1 p.2 (1 : D.host.E) i j))
  rw [TensorProduct.tmul_smul, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm, Matrix.single_apply, Matrix.single_apply]
  split_ifs
  · rw [mul_pair_one (congrFun (congrFun ht p.1) p.2)]
  · rw [TensorProduct.tmul_zero, mul_zero, mul_zero, mul_zero]
end GlobalTheory.PlaceDatum
