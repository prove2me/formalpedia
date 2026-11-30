-- Prove2me | Theorems.hex_17.hex_39.Thm_UpperTheory_V_Z_Sym_Glob_finG_cls
-- name    : UpperTheory.V.Z.Sym.Glob.finG_cls
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:44.310333+00:00
-- url     : https://prove2.me/theorems/1739e14a-1b99-521d-8d50-df3f22e56bc6
-- title:
--   Glob: fin G cls
-- statement:
--   The Glob construction uses the fin G cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGCls.lean#L294-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGCls.lean#L294-L326

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_55.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
open scoped TensorProduct

theorem UpperTheory.V.Z.Sym.Glob.finG_cls {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {Δ : F} (hneg : ∀ σ : F →+* ℝ, σ Δ < 0)
    (ι : U3 Δ →* GA Δ) (hι : IsIotaG ι) :
    ∃ S : Finset (GA Δ), ∀ g, ∃ γ, ∃ s ∈ S, ∃ u : GA Δ, (∀ v, u.1 v ∈ KU (Ov v) (cv v Δ)) ∧ g = ι γ * s * u := by sorry
