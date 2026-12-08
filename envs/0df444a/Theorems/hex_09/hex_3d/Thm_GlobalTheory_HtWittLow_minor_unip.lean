-- Prove2me | Theorems.hex_09.hex_3d.Thm_GlobalTheory_HtWittLow_minor_unip
-- name    : GlobalTheory.HtWittLow.minor_unip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:04:42.293327+00:00
-- url     : https://prove2.me/theorems/093dfac3-3c38-552a-ae41-ffcd351f27da
-- title:
--   Ht Witt Low: minor unip
-- statement:
--   The Ht Witt Low construction uses the minor unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L79-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo.lean#L79-L98

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_57.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightLeOfNoShortVectorStatement
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeAdelicVectorSizeProductMulUnitaryQuotientHeighStatement
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_77.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipo
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtWittLow
open Matrix
open scoped NNReal
variable {R : Type} [CommRing R]
variable (N : R → ℝ≥0) (κ : ℕ → ℝ≥0) (hmul : ∀ x y, N (x * y) ≤ N x * N y) (hone : N 1 ≤ 1) (hneg : ∀ x, N (-x) = N x)
  (hsum : ∀ (ι : Type) [Fintype ι] (f : ι → R) (c : ℝ≥0), (∀ i, N (f i) ≤ c) → N (∑ i, f i) ≤ κ (Fintype.card ι) * c)

theorem GlobalTheory.HtWittLow.minor_unip {m k ρ : ℕ} (γ n : Matrix (Fin m) (Fin m) R) (e : Matrix (Fin m) (Fin ρ) R)
    (i₀ : Matrix (Fin m) (Fin k) R) (T : Matrix (Fin ρ) (Fin ρ) R) (b : Matrix (Fin ρ) (Fin k) R)
    (hT : ∀ j i, i ≤ j → T j i = 0) (h1 : n * e = e + e * T) (h2 : n * i₀ = i₀ + e * b) (y : Fin k → R)
    (r : Fin ρ ⊕ Unit → Fin m) :
    ((γ * n * fromCols e (replicateCol Unit (i₀ *ᵥ y))).submatrix r id).det =
      ((γ * fromCols e (replicateCol Unit (i₀ *ᵥ y))).submatrix r id).det := by sorry
