-- Prove2me | Theorems.hex_46.hex_1d.Thm_GlobalTheory_CompanionTheory_DualAct_act_star_invT
-- name    : GlobalTheory.CompanionTheory.DualAct.act_star_invT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:49:04.331111+00:00
-- url     : https://prove2.me/theorems/461db234-47d0-5a82-adbc-aa07885d14d3
-- title:
--   Dual Act: act star inv T
-- statement:
--   The Dual Act construction uses the act star inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartStarInvT.lean#L80-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ChartStarInvT.lean#L80-L97

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_2e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartStarInvT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec GlobalTheory.SmGL GlobalTheory.ThetaPull
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualAct
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CompanionTheory.DualAct.act_star_invT (o : Op E a) (φ ψ χ : Sm E a)
    (hψ : ∀ g, ψ.1 g = star (φ.1 (invT a (Ad E) g)))
    (hχ : ∀ g, χ.1 g = star ((act (invTOp o) φ).1 (invT a (Ad E) g))) :
    act o ψ = χ := by sorry
