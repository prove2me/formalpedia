-- Prove2me | Theorems.hex_04.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_IsScaleStable_inter
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.IsScaleStable.inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:15:53.737649+00:00
-- url     : https://prove2.me/theorems/04a9fd1e-7615-5176-81ed-439de42f09ad
-- title:
--   Is Scale Stable: inter
-- statement:
--   The Is Scale Stable construction uses the inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IsSigmaCompactConeInter.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IsSigmaCompactConeInter.lean#L42-L44

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Theorems.hex_9c.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsConeSetB_inter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix
open scoped ENNReal

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.IsScaleStable.inter {n : ℕ} {S T : Set (EuclideanSpace ℂ (Fin n))} (hS : IsScaleStable S)
    (hT : IsScaleStable T) : IsScaleStable (S ∩ T) := by sorry
