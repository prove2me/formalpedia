-- Prove2me | Theorems.hex_14.hex_7f.Thm_PsiCondAllPf_unram_of
-- name    : PsiCondAllPf.unram_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:44:44.451081+00:00
-- url     : https://prove2.me/theorems/147febf6-b9f6-4f3a-b53b-2177a160b741
-- title:
--   Psi Cond All Pf: unram of
-- statement:
--   The Psi Cond All Pf construction uses the unram of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L48-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L48-L57

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable {F : Type} [Field F] [NumberField F]

theorem PsiCondAllPf.unram_of (p : ℕ) (hp : p.Prime) (v : HeightOneSpectrum (𝓞 F))
    (hv : ((p : ℕ) : 𝓞 F) ∈ v.asIdeal)
    (he : (Ideal.span {(p : ℤ)}).ramificationIdx' v.asIdeal = 1) : Algebra.IsUnramifiedAt ℤ v.asIdeal := by sorry
