-- Prove2me | Theorems.hex_0b.hex_f6.Thm_UpperTheory_inertia_fixes_of_frobenius_annihilated_mem_fil_zero
-- name    : UpperTheory.inertia_fixes_of_frobenius_annihilated_mem_fil_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:34:20.015725+00:00
-- url     : https://prove2.me/theorems/0bf67eb5-51b7-5844-9a8e-65bf02c156de
-- title:
--   Upper Theory: inertia fixes of frobenius annihilated mem fil zero
-- statement:
--   The Upper Theory construction uses the inertia fixes of frobenius annihilated mem fil zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/InertiaFixesOfFrobeniusAnnihilatedMemFilZero.lean#L32-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/InertiaFixesOfFrobeniusAnnihilatedMemFilZero.lean#L32-L87

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_45.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsAlgebraicElementOfAlgebraicVectorSubspace
import Definitions.hex_a8.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_InertiaFixesOfFrobeniusAnnihilatedMemFilZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology Polynomial

theorem UpperTheory.inertia_fixes_of_frobenius_annihilated_mem_fil_zero :
    ∀ {l : ℕ} [Fact l.Prime] (P : ℤ_[l][X]), P.Monic → IsUnit (P.coeff 0) → ∀ x : Bcr l, aeval ((PP l).φB.toLinearMap : Module.End ℚ_[l] (Bcr l)) (P.map (algebraMap ℤ_[l] ℚ_[l])) x = 0 → (∀ i : ℕ, (PP l).ιB (((PP l).φB)^[i] x) ∈ ((PP l).PD (botExt l)).Fil 0) → ∀ g ∈ Iq l, (PP l).actQ g x = x := by sorry
