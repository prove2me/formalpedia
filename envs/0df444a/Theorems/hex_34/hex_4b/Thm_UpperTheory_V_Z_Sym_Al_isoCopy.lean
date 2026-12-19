-- Prove2me | Theorems.hex_34.hex_4b.Thm_UpperTheory_V_Z_Sym_Al_isoCopy
-- name    : UpperTheory.V.Z.Sym.Al.isoCopy
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:37:25.51628+00:00
-- url     : https://prove2.me/theorems/344b416e-4cc9-545b-9930-3faa8b17d079
-- title:
--   Al: iso Copy
-- statement:
--   The Al construction uses the iso Copy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/IsoCopy.lean#L45-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/SmoothDepth/OpenLevelSubgroups/IsoCopy.lean#L45-L98

import Definitions.hex_fa.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_ContCoef
import Definitions.hex_b1.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_SmoothDepth_OpenLevelSubgroups_IsoCopy
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL Formalism.BasicNotions
open UpperTheory.V.W (Plc Lp)
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.Al

theorem UpperTheory.V.Z.Sym.Al.isoCopy :
    ∀ (H T M : Type) [Group H] [AddCommGroup T] [Module ℂ T] [AddCommGroup M] [Module ℂ M] (τ : Representation ℂ H T) (μ : Representation ℂ H M),
        τ.IsIrreducible → (⨆ f : {f : T →ₗ[ℂ] M // ∀ h x, f (τ h x) = μ h (f x)}, LinearMap.range f.1) = ⊤ →
        (∀ v : M, v ≠ 0 → ∃ p : M →ₗ[ℂ] T, (∀ h x, p (μ h x) = τ h (p x)) ∧ p v ≠ 0) ∧
        ∀ (N I : Type) [AddCommGroup N] [Module ℂ N] [Finite I] (ν : Representation ℂ H N) (q : I → N →ₗ[ℂ] M),
          (∀ i h x, q i (ν h x) = μ h (q i x)) → (∀ x, (∀ i, q i x = 0) → x = 0) → Nontrivial N →
          ∃ f : T →ₗ[ℂ] N, f ≠ 0 ∧ ∀ h x, f (τ h x) = ν h (f x) := by sorry
