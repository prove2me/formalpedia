-- Prove2me | Theorems.hex_34.hex_c2.Thm_P2M_UpperTheory_V_Z_Sym_Glob_finG_stab__cd875a2f30cc
-- name    : P2M_UpperTheory_V_Z_Sym_Glob_finG_stab__cd875a2f30cc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:22:09.39463+00:00
-- url     : https://prove2.me/theorems/34c2e149-cff2-5fad-9e42-44add8715693
-- title:
--   P2 M Upper Theory V Z Sym Glob fin G stab  cd875a2f30cc: P2 M Upper Theory V Z Sym Glob fin G stab  cd875a2f30cc
-- statement:
--   The P2 M Upper Theory V Z Sym Glob fin G stab  cd875a2f30cc construction uses the P2 M Upper Theory V Z Sym Glob fin G stab  cd875a2f30cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L379-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinGStab.lean#L379-L407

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

theorem P2M_UpperTheory_V_Z_Sym_Glob_finG_stab__cd875a2f30cc {D : Dat Δ} {V : Type} [AddCommGroup V] [Module ℂ V] {ch : F → ℂ} {B : Base (U3 Δ) (GA Δ) V} {s : B.Tw}
    (hD : D.Ok) (hB : D.IsBG ch B s) (g : GA Δ) :
    B.Γ₀.relIndex ((B.U.map (MulAut.conj g).toMonoidHom).comap B.ι) ≠ 0 := by sorry

alias «UpperTheory».«V».«Z».«Sym».«Glob».«finG_stab'» := P2M_UpperTheory_V_Z_Sym_Glob_finG_stab__cd875a2f30cc
