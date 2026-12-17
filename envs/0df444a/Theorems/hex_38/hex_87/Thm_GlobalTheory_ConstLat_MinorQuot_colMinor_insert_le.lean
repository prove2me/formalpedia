-- Prove2me | Theorems.hex_38.hex_87.Thm_GlobalTheory_ConstLat_MinorQuot_colMinor_insert_le
-- name    : GlobalTheory.ConstLat.MinorQuot.colMinor_insert_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:52:47.933945+00:00
-- url     : https://prove2.me/theorems/388763fa-91fd-5988-8ef4-c38d0422b90c
-- title:
--   Minor Quot: col Minor insert le
-- statement:
--   The Minor Quot construction uses the col Minor insert le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L98-L108

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.MinorQuot
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (H : Matrix (Fin n) (Fin g) K)

theorem GlobalTheory.ConstLat.MinorQuot.colMinor_insert_le (hw : IsNonarchimedean w) (S : Finset (Fin g)) {i : Fin g} (hi : i ∉ S)
    (u : Fin g → K) (hu1 : u i = 1) (hu : ∀ l, l ∉ S → l ≠ i → u l = 0) :
    colMinor w H (insert i S) ≤ colMinor w H S * supN w (H.mulVec u) := by sorry
