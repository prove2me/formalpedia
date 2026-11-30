-- Prove2me | Theorems.hex_0c.hex_1e.Thm_UpperTheory_V_Z_Sym_Glob_stab_fin_L
-- name    : UpperTheory.V.Z.Sym.Glob.stab_fin_L
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:22:08.650266+00:00
-- url     : https://prove2.me/theorems/0c1e29c5-8330-56d3-ab82-6616a961531d
-- title:
--   Glob: stab fin L
-- statement:
--   The Glob construction uses the stab fin L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L161-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L161-L269

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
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
variable {F : Type} [Field F] [NumberField F] {Δ : F}

theorem UpperTheory.V.Z.Sym.Glob.stab_fin_L [IsTotallyReal F] (hneg : ∀ σ : F →+* ℝ, σ Δ < 0) (N : 𝓞 F) (hN : N ≠ 0) :
    {x : Lsq F Δ | (∀ v : Pl F, IsIntegral (Ov v) (cv v (N : F) • lmap (cv v) Δ x)) ∧
      ∀ σ : F →+* ℝ, σ (x.re ^ 2 - Δ * x.im ^ 2) ≤ 1}.Finite := by sorry
