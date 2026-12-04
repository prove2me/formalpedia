-- Prove2me | Theorems.hex_19.hex_26.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohT_liftT_iotaCompat
-- name    : Formalism.L2.SG.Pf.RowForm.LiftRowCohT.liftT_iotaCompat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:49:41.014937+00:00
-- url     : https://prove2.me/theorems/1926077d-1938-55ea-a7bf-fc3d83617a09
-- title:
--   Lift Row Coh T: lift T iota Compat
-- statement:
--   The Lift Row Coh T construction uses the lift T iota Compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCohT.lean#L73-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCohT.lean#L73-L99

import Mathlib
import Definitions.hex_33.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCoh
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Theorems.hex_e8.hex_78.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_04.hex_7c.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_one__53f5c1665cca
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_9c.hex_4f.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_maps_X
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open PI.DCRelEquiv.UnitaryGroupMassFormula (nlam_maps_X nlam_inv nlam_mul mem_orth_iff isom_app gmap_mul' gmap_inv' gmap_one')
open Formalism.L2.SG.Pf.RowForm.LiftRowCohT
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V}

theorem Formalism.L2.SG.Pf.RowForm.LiftRowCohT.liftT_iotaCompat {T T' : E} {F : LFlag S r T} {F₁ F₂ F₃ : LFlag S r T'} {β β' n : S.V ≃ₗ[E] S.V} {g : ℕ}
    (hc : IotaCompat Λ F F₁ F₂ β g) (hn : n ∈ NLam Λ F)
    (hX : Xsp F₃ = (Xsp F₂).map (n : S.V →ₗ[E] S.V))
    (hβΛ : ∀ x' ∈ Lrep Λ F₁, β x' ∈ Λ)
    (hβ' : ∀ x' ∈ Lrep Λ F₁, β' x' - n (β x') ∈ XLam Λ F₃) :
    IotaCompat Λ F F₁ F₃ β' g := by sorry
