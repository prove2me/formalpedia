-- Prove2me | Theorems.hex_45.hex_18.Thm_GroundTheory_PAdicHodge_exists_forall_mem_filTensor
-- name    : GroundTheory.PAdicHodge.exists_forall_mem_filTensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:40.507134+00:00
-- url     : https://prove2.me/theorems/4518654c-ff18-5d65-b705-f2ff0d379af6
-- title:
--   PAdic Hodge: exists forall mem fil Tensor
-- statement:
--   The PAdic Hodge construction uses the exists forall mem fil Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L295-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L295-L304

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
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

theorem GroundTheory.PAdicHodge.exists_forall_mem_filTensor {ι : Type*} (s : Finset ι) (x : ι → 𝔹dR ⊗[ℚ_[p]] V) :
    ∃ i : ℤ, ∀ j ∈ s, x j ∈ filTensor K V i := by sorry
