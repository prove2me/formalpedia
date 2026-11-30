-- Prove2me | Theorems.hex_0e.hex_26.Thm_GroundTheory_Arith_Abelian_kodaira_neron
-- name    : GroundTheory.Arith.Abelian.kodaira_neron
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:38:02.536203+00:00
-- url     : https://prove2.me/theorems/0e261ce4-a6ac-5aef-98b2-271a3aaf21e4
-- title:
--   Abelian: kodaira neron
-- statement:
--   The Abelian construction uses the kodaira neron property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L270-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L270-L293

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
local notation "v" => addVal 𝒪

theorem GroundTheory.Arith.Abelian.kodaira_neron [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))] :
    Finite ((curveK K W).Point ⧸ E0 K W) ∧
    (¬(W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪 →
      Nat.card ((curveK K W).Point ⧸ E0 K W) ≤ 4) ∧
    ((W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪 →
      IsAddCyclic ((curveK K W).Point ⧸ E0 K W) ∧
        (Nat.card ((curveK K W).Point ⧸ E0 K W) : ℕ∞) = v W.Δ) := by sorry
