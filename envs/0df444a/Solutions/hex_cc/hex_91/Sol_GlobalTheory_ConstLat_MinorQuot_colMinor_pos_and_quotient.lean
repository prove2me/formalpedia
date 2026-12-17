-- Prove2me | solution 1 for GlobalTheory.ConstLat.MinorQuot.colMinor_pos_and_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:08:28.896487+00:00
-- url     : https://prove2.me/submissions/02d23059-3421-4628-a787-87ad56c61469

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
import Theorems.hex_38.hex_87.Thm_GlobalTheory_ConstLat_MinorQuot_colMinor_insert_le
import Theorems.hex_62.hex_80.Thm_GlobalTheory_ConstLat_MinorQuot_exists_le_colMinor_insert
import Theorems.hex_30.hex_03.Thm_GlobalTheory_ConstLat_MinorQuot_colMinor_pos
import Theorems.hex_2c.hex_05.Thm_GlobalTheory_ConstLat_MinorQuot_injective_of_colMinor_pos
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
namespace GlobalTheory.ConstLat.MinorQuot
theorem _root_.solution : ∀ {K : Type} [Field K] (w : AbsoluteValue K ℝ), IsNonarchimedean w → ∀ {n g : ℕ} (H : Matrix (Fin n) (Fin g) K),
    (0 < colMinor w H Finset.univ ↔ Function.Injective H.mulVec) ∧
    (Function.Injective H.mulVec → (∀ S, 0 < colMinor w H S) ∧ ∀ (S : Finset (Fin g)) (i : Fin g), i ∉ S →
      (∀ u : Fin g → K, u i = 1 → (∀ l, l ∉ S → l ≠ i → u l = 0) →
        colMinor w H (insert i S) ≤ colMinor w H S * supN w (H.mulVec u)) ∧
      ∃ u : Fin g → K, u i = 1 ∧ (∀ l, l ∉ S → l ≠ i → u l = 0) ∧
        colMinor w H (insert i S) = colMinor w H S * supN w (H.mulVec u)) := by
  intro K _ w hw n g H
  refine ⟨⟨injective_of_colMinor_pos w H, fun h => colMinor_pos w H h _⟩, fun h =>
    ⟨colMinor_pos w H h, fun S i hi => ⟨colMinor_insert_le w H hw S hi, ?_⟩⟩⟩
  obtain ⟨u, h1, h2, h3⟩ := exists_le_colMinor_insert w H S hi (colMinor_pos w H h S)
  exact ⟨u, h1, h2, le_antisymm (colMinor_insert_le w H hw S hi u h1 h2) h3⟩
end GlobalTheory.ConstLat.MinorQuot
