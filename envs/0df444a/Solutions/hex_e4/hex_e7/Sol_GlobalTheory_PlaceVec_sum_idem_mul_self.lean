-- Prove2me | solution 1 for GlobalTheory.PlaceVec.sum_idem_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:20:40.859217+00:00
-- url     : https://prove2.me/submissions/f9079262-8068-42e1-a4fc-4dbc44200854

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledFiniteMatrixMemLattice
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Theorems.hex_ab.hex_4c.Thm_GlobalTheory_PlaceVec_idem_eq_zero_of_sum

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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.PlaceVec
open GlobalTheory.PlaceModel GlobalTheory.AdelicLatMove
namespace GlobalTheory.PlaceVec
theorem _root_.solution {A ι : Type} [CommRing A] (tf : ∀ (n : ℕ) (z : A), 0 < n → n * z = 0 → z = 0)
    (σ : A →+* A) (p : ι → A) (s : Finset ι) (hp : ∀ i ∈ s, p i * p i = p i)
    (h0 : (∑ i ∈ s, p i) * σ (∑ i ∈ s, p i) = 0)
    (h : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → p i * σ (p j) = 0 → p j * σ (p i) = 0 → p i * p j = 0) :
    (∑ i ∈ s, p i) * (∑ i ∈ s, p i) = ∑ i ∈ s, p i := by
  rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product'] at h0
  have hz := idem_eq_zero_of_sum tf (fun x : ι × ι => p x.1 * σ (p x.2)) _ (fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
    rw [mul_mul_mul_comm, ← map_mul, hp _ h1, hp _ h2]) h0
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hji => ?_) (fun h => absurd hi h), hp i hi]
  exact h i hi j hj hji (hz (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)) (hz (j, i) (Finset.mem_product.2 ⟨hj, hi⟩))
end GlobalTheory.PlaceVec
