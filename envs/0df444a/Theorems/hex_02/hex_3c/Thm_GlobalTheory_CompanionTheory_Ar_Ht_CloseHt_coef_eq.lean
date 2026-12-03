-- Prove2me | Theorems.hex_02.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_CloseHt_coef_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Ht.CloseHt.coef_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:03:18.670645+00:00
-- url     : https://prove2.me/theorems/023c56c9-78eb-50bb-b235-1e5e16ed17e9
-- title:
--   Close Ht: coef eq
-- statement:
--   The Close Ht construction uses the coef eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootHeightDifferenceBound.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootHeightDifferenceBound.lean#L137-L141

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_7f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VerticalBoundHeightCompareStatement
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_3d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootHeightDifferenceBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.CloseHt
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Ht.CloseHt.coef_eq {M R : RootModel Ψ N} (h : M.kA = R.kA) (lam : Wt Ψ N) (s : ℝ) (j : Option (Ψ × Fin N)) :
    M.coef lam s j = R.coef lam s j := by sorry
