-- Prove2me | Theorems.hex_11.hex_1f.Thm_UpperTheory_V_Z_Sym_Glob_sideGTerm
-- name    : UpperTheory.V.Z.Sym.Glob.sideGTerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:45.574635+00:00
-- url     : https://prove2.me/theorems/111f890e-76c1-5aa1-af32-dc4ce08b1923
-- title:
--   Glob: side GTerm
-- statement:
--   The Glob construction uses the side GTerm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/SideGTerm.lean#L7-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/SideGTerm.lean#L7-L115

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_6a.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_GqIndex
import Definitions.hex_3c.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_CentFin
import Definitions.hex_1c.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_SideGTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Loc

theorem UpperTheory.V.Z.Sym.Glob.sideGTerm :
    ∀ (Γ G V H : Type) [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V] [Group H] (B : Base Γ G V), B.Fin →
    ∀ (s : B.Tw) (f : G → ℂ), s.IsTest f → B.ω = 1 → B.Γ₀ = ⊥ → ∀ (δ n : Γ) (i : H →* Γ), n ∉ i.range →
    (∀ x, x⁻¹ * δ * s.θΓ x = δ ↔ x ∈ i.range ∨ n * x ∈ i.range) → ∀ (U : Subgroup G) (H₀ : Subgroup H), B.U = U → i.ker = H₀ →
    2 * s.term f δ = LinearMap.trace ℂ V (B.W δ ∘ₗ s.Θ) * gqOn (B.ι.comp i) H₀ U (fun y => f (y.out⁻¹ * B.ι δ * s.θ y.out)) := by sorry
