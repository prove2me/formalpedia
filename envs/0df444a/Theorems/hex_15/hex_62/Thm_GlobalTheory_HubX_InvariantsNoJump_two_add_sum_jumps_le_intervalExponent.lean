-- Prove2me | Theorems.hex_15.hex_62.Thm_GlobalTheory_HubX_InvariantsNoJump_two_add_sum_jumps_le_intervalExponent
-- name    : GlobalTheory.HubX.InvariantsNoJump.two_add_sum_jumps_le_intervalExponent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:33:45.752486+00:00
-- url     : https://prove2.me/theorems/1562f65f-974c-57f2-829d-6f4dade43fe9
-- title:
--   Invariants No Jump: two add sum jumps le interval Exponent
-- statement:
--   The Invariants No Jump construction uses the two add sum jumps le interval Exponent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionExponentKillsInvariantsNoJumpZero.lean#L19-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TorsionExponentKillsInvariantsNoJumpZero.lean#L19-L47

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_6a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsVanishAtPrimeOfAdmissibleStatement
import Definitions.hex_cd.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamAll
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionExponentKillsInvariantsNoJumpZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.InvariantsNoJump

theorem GlobalTheory.HubX.InvariantsNoJump.two_add_sum_jumps_le_intervalExponent (S : LocalSituation.Sit) (Y : LocLat S.G S.Qp S.LL S.O) (τ : S.K →ₐ[S.Qp] S.LL) (l m vd : ℕ)
    (hfin : (LocalSituation.Jset S Y).Finite) (h0 : ¬ IsJumpV S.PD Y.ρ τ 0) :
    2 + ∑ᶠ (u : ℤ) (_ : IsJumpV S.PD Y.ρ τ u), (m + LocalSituation.vZ l u) ≤ LocalSituation.cLL l m vd (LocalSituation.Jset S Y) 0 1 := by sorry
