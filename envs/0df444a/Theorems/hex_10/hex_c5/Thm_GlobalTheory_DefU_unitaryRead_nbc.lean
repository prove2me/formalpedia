-- Prove2me | Theorems.hex_10.hex_c5.Thm_GlobalTheory_DefU_unitaryRead_nbc
-- name    : GlobalTheory.DefU.unitaryRead_nbc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:26.363149+00:00
-- url     : https://prove2.me/theorems/10c5318e-7cd1-5bf2-a618-a2467ac3a684
-- title:
--   Def U: unitary Read nbc
-- statement:
--   The Def U construction uses the unitary Read nbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean#L631-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousMapPFin.lean#L631-L645

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open Formalism.MainNotions.N GlobalTheory.DefiniteBC
attribute [local instance] host_isCMField
variable {R : Ranks} (H : Host R)
variable {H} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.DefU.unitaryRead_nbc {rc : RecMap A} {emb inj loc sat sph inf}
    (hrc : ∀ w (σ σ' : LocIrr w R.nV), Nonempty (σ.ρ.Equiv σ'.ρ) → rc w R.nV σ = rc w R.nV σ')
    (hloc : ∀ (π : AU H.E R.nV) w σ σ', IsSplitPl H w → π.IsLoc w σ → π.IsLoc w σ' → σ = σ')
    (hsat : ∀ (π : AU H.E R.nV) w, ¬ IsSplitPl H w → π.Sph w → ∃ α, π.IsSat w α)
    (hwt : ∀ (π : AU H.E R.nV) τ, ∃ lam, π.HasWt τ lam) :
    UnitaryRead (nbc rc emb inj loc sat sph inf) rc := by sorry
