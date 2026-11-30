-- Prove2me | Theorems.hex_3d.hex_7e.Thm_PI_UnitaryGroupMassFormula_BetaModX_Iota_mem_of_local
-- name    : PI.UnitaryGroupMassFormula.BetaModX.Iota.mem_of_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:52:47.900939+00:00
-- url     : https://prove2.me/theorems/3d7e03e5-1105-501f-bc6b-04cc65f86b5c
-- title:
--   Iota: mem of local
-- statement:
--   The Iota construction uses the mem of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/IotaSurjectiveHolds.lean#L122-L135

import Mathlib
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_8e.hex_d1.Def_Lemmata_GeneralBFactThirdSide_Imports
import Definitions.hex_14.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_IotaSurjectiveHolds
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX PI.UnitaryGroupMassFormula.BetaModX.Iota
variable {E : Type} [Field E] [NumberField E]

theorem PI.UnitaryGroupMassFormula.BetaModX.Iota.mem_of_local {M : Type} [AddCommGroup M] [Module (𝓞 E) M] (N : Submodule (𝓞 E) M) (x : M) (g : 𝓞 E)
    (hg : g ≠ 0) (hgx : g • x ∈ N)
    (hloc : ∀ P : HeightOneSpectrum (𝓞 E), g ∈ P.asIdeal → ∃ s, s ∉ P.asIdeal ∧ s • x ∈ N) : x ∈ N := by sorry
