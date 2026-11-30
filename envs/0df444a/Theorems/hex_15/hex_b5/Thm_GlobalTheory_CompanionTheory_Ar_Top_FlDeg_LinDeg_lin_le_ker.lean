-- Prove2me | Theorems.hex_15.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_lin_le_ker
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.lin_le_ker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:02:57.326861+00:00
-- url     : https://prove2.me/theorems/15b53abc-d50b-5f4d-930c-b705ea44f191
-- title:
--   Lin Deg: lin le ker
-- statement:
--   The Lin Deg construction uses the lin le ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L46-L52

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]
variable [DecidableEq σ]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.lin_le_ker {U : Submodule F (σ → F)} (l : (σ → F) →ₗ[F] F) (h : U ≤ LinearMap.ker l) :
    lin U ≤ RingHom.ker (eval fun q => l (Pi.single q 1)) := by sorry
