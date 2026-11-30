-- Prove2me | Theorems.hex_26.hex_c1.Thm_GroundTheory_PAdicHodge_isDeRham_iff_finrank
-- name    : GroundTheory.PAdicHodge.isDeRham_iff_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:31.667579+00:00
-- url     : https://prove2.me/theorems/26c1fe2d-195c-54f5-85fb-028d64d67561
-- title:
--   PAdic Hodge: is De Rham iff finrank
-- statement:
--   The PAdic Hodge construction uses the is De Rham iff finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L224-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L224-L225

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
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (ρ : Representation ℚ_[p] Gal(PadicAlgCl p/K) V)
variable [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] V]
omit [FiniteDimensional ℚ_[p] V]

theorem GroundTheory.PAdicHodge.isDeRham_iff_finrank : IsDeRham K ρ ↔ finrank K (DdR K ρ) = finrank ℚ_[p] V := by sorry
