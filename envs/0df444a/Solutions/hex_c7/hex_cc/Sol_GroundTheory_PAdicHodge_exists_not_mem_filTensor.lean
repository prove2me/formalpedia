-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_not_mem_filTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:44:47.36831+00:00
-- url     : https://prove2.me/submissions/bca30b87-7d22-45dc-8866-ec3273bb0d02

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_bc.hex_dc.Thm_GroundTheory_PAdicHodge_bDeRham_exists_not_mem_fil
import Theorems.hex_74.hex_f0.Thm_GroundTheory_PAdicHodge_mem_filTensor_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (V : Type*) [AddCommGroup V]
  [Module ℚ_[p] V]
variable {K V}
variable [FiniteDimensional ℚ_[p] V]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : 𝔹dR ⊗[ℚ_[p]] V} (hx : x ≠ 0) :
    ∃ i : ℤ, x ∉ filTensor K V i := by
  let v := Module.finBasis ℚ_[p] V
  have : (Algebra.TensorProduct.basis 𝔹dR v).repr x ≠ 0 := by
    rwa [Ne, LinearEquiv.map_eq_zero_iff]
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 this
  obtain ⟨i, hi⟩ := bDeRham_exists_not_mem_fil hj
  exact ⟨i, fun h => hi ((mem_filTensor_iff v).1 h j)⟩
end GroundTheory.PAdicHodge
