-- Prove2me | Theorems.hex_0d.hex_72.Thm_GlobalTheory_ConstLat_MinorQuot_mulVec_eq_sum
-- name    : GlobalTheory.ConstLat.MinorQuot.mulVec_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:53:24.423484+00:00
-- url     : https://prove2.me/theorems/0d72420f-6176-50fb-82ae-556f1caecad8
-- title:
--   Minor Quot: mul Vec eq sum
-- statement:
--   The Minor Quot construction uses the mul Vec eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L64-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L64-L69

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

theorem GlobalTheory.ConstLat.MinorQuot.mulVec_eq_sum {k : ℕ} {S : Finset (Fin g)} (e : Fin k ≃ S) (u : Fin g → K) (hu : ∀ l, l ∉ S → u l = 0)
    (r : Fin n) : H.mulVec u r = ∑ j, u (e j).1 * H r (e j).1 := by sorry
