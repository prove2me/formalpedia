-- Prove2me | Theorems.hex_0e.hex_fc.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_mem_localization_of_smul_mem__07b2279a4b1c
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaModX_mem_localization_of_smul_mem__07b2279a4b1c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:47.718935+00:00
-- url     : https://prove2.me/theorems/0efce29b-03ad-54de-9173-7e7a51f2bb88
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Mod X mem localization of smul mem  07b2279a4b1c: P2 M PI Unitary Group Mass Formula Beta Mod X mem localization of smul mem  07b2279a4b1c
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Mod X mem localization of smul mem  07b2279a4b1c construction uses the P2 M PI Unitary Group Mass Formula Beta Mod X mem localization of smul mem  07b2279a4b1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/LatticeSubOrthogonalHolds.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/LatticeSubOrthogonalHolds.lean#L28-L33

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_32.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_LatticeSubOrthogonalHolds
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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef IsDedekindDomain
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module (𝓞 E) V]

theorem P2M_PI_UnitaryGroupMassFormula_BetaModX_mem_localization_of_smul_mem__07b2279a4b1c (p : Ideal (𝓞 E)) [p.IsPrime] (L : Submodule (𝓞 E) V) (x : V) (s : 𝓞 E) (hs : s ∉ p)
    (h : s • x ∈ Formalism.HermitianLatticesTheory.localization₂ p L) : x ∈ Formalism.HermitianLatticesTheory.localization₂ p L := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaModX».«mem_localization_of_smul_mem'» := P2M_PI_UnitaryGroupMassFormula_BetaModX_mem_localization_of_smul_mem__07b2279a4b1c
