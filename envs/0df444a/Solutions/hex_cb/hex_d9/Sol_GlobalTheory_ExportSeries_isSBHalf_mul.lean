-- Prove2me | solution 1 for GlobalTheory.ExportSeries.isSBHalf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:21.909567+00:00
-- url     : https://prove2.me/submissions/aa4b0e38-1467-4b08-ad59-8e65a9964a92

import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_59.hex_41.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TranslateMemCoefLatFn
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_96.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPlaceModelPlaceMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D}
namespace GlobalTheory.ExportSeries
theorem _root_.solution {m n : ℕ} {e : AE D} {Λ : AddSubgroup (Mx D m n)} {Φ Φ' : Mx D m n → ℂ} (h : IsSBHalf e Λ Φ)
    (h' : IsSBHalf e Λ Φ') : IsSBHalf e Λ fun x => Φ x * Φ' x := by
  obtain ⟨a1, k, hk, a2, a3⟩ := h
  obtain ⟨-, k', hk', b2, -⟩ := h'
  have hh : ∀ (j : ℕ) (u : Mx D m n), IsHalf e u → IsHalf e (j • u) := fun j u hu a b => by
    change e * (j • u a b) = j • u a b
    rw [mul_smul_comm, hu]
  refine ⟨fun t ht => a1 t (left_ne_zero_of_mul ht), k * k', Nat.mul_pos hk hk', fun u hu hu' t => ?_, fun t ht => ?_⟩
  · have e1 := a2 _ (nsmul_mem hu k') (hh k' u hu') t
    have e2 := b2 _ (nsmul_mem hu k) (hh k u hu') t
    rw [smul_smul] at e1 e2
    beta_reduce
    rw [e1, mul_comm k k', e2]
  · rw [mul_comm, mul_smul]
    exact nsmul_mem (a3 t (left_ne_zero_of_mul ht)) k'
end GlobalTheory.ExportSeries
