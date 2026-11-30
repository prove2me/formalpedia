-- Prove2me | Theorems.hex_42.hex_76.Thm_GroundTheory_PAdicHodge_bDeRham_exists_forall_mem_fil
-- name    : GroundTheory.PAdicHodge.bDeRham_exists_forall_mem_fil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:40.359609+00:00
-- url     : https://prove2.me/theorems/427688d6-575c-5e92-b1a6-9fdc06a8249b
-- title:
--   PAdic Hodge: b De Rham exists forall mem fil
-- statement:
--   The PAdic Hodge construction uses the b De Rham exists forall mem fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L105-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRInvariants.lean#L105-L114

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

theorem GroundTheory.PAdicHodge.bDeRham_exists_forall_mem_fil {ι : Type*} (s : Finset ι) (c : ι → 𝔹dR) :
    ∃ i : ℤ, ∀ j ∈ s, c j ∈ Fil i := by sorry
