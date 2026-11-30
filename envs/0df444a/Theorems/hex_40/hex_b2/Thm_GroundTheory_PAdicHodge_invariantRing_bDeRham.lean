-- Prove2me | Theorems.hex_40.hex_b2.Thm_GroundTheory_PAdicHodge_invariantRing_bDeRham
-- name    : GroundTheory.PAdicHodge.invariantRing_bDeRham
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:31.712274+00:00
-- url     : https://prove2.me/theorems/40b24667-994b-53ee-8761-b1cc340ebd53
-- title:
--   PAdic Hodge: invariant Ring b De Rham
-- statement:
--   The PAdic Hodge construction uses the invariant Ring b De Rham property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L194-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L194-L196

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
variable [FiniteDimensional ℚ_[p] K]

theorem GroundTheory.PAdicHodge.invariantRing_bDeRham :
    invariantRing Gal(PadicAlgCl p/K) ℚ_[p] 𝔹dR = (IsScalarTower.toAlgHom ℚ_[p] K 𝔹dR).range := by sorry
