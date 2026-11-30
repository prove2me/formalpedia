-- Prove2me | Theorems.hex_02.hex_d5.Thm_GroundTheory_PAdicHodge_grEquiv_tBdR_gal_smul
-- name    : GroundTheory.PAdicHodge.grEquiv_tBdR_gal_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:39:56.947779+00:00
-- url     : https://prove2.me/theorems/02d5c54c-d525-5a2e-8a1f-f93ddb6371a6
-- title:
--   PAdic Hodge: gr Equiv t Bd R gal smul
-- statement:
--   The PAdic Hodge construction uses the gr Equiv t Bd R gal smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L82-L88

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Theorems.hex_e7.hex_ce.Thm_GroundTheory_PAdicHodge_gal_smul_mem_fil
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR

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
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.grEquiv_tBdR_gal_smul (σ : Gal(PadicAlgCl p/L)) {i : ℤ}
    (x : IsPerfectoidField.fil ℂ_[p] p i) :
    IsPerfectoidField.grEquiv maximalIdeal_eq_span_tBdR i
        (Submodule.Quotient.mk ⟨σ • (x : 𝔹dR), gal_smul_mem_fil σ x.2⟩) =
      cpTwistRep L i σ
        (IsPerfectoidField.grEquiv maximalIdeal_eq_span_tBdR i (Submodule.Quotient.mk x)) := by sorry
