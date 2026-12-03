-- Prove2me | solution 1 for GlobalTheory.SW.Lev.dat_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:57.406464+00:00
-- url     : https://prove2.me/submissions/2494c5db-ae35-4151-9f62-9c16a868aa78

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_SW_Lev_red_congr
import Theorems.hex_50.hex_1d.Thm_GlobalTheory_SW_Lev_dat_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
variable {D}
variable {n : ℕ} (hn : r ≤ n)
namespace GlobalTheory.SW.Lev
theorem _root_.solution {y y' : Matrix (Fin n) (Fin r) E} (h : ∀ k, Cong X D.𝔪 (y k) (y' k)) :
    D.dat hn y = D.dat hn y' := by
  by_cases H : (∃ k : D.J, D.Red (fun i => y' (Fin.castLE hn i)) k) ∧
      ∀ k : Fin n, r ≤ (k : ℕ) → Cong X D.𝔪 (y' k) 0
  · obtain ⟨⟨k, hk⟩, H⟩ := H
    rw [dat_pos hn hk H, dat_pos hn (red_congr (fun i => h _) hk)
      fun j hj => cong_trans (h j) (H j hj)]
  · rw [Level.dat, Level.dat, dif_neg H, dif_neg]
    rintro ⟨⟨k, hk⟩, H'⟩
    exact H ⟨⟨k, red_congr (fun i => cong_symm (h _)) hk⟩,
      fun j hj => cong_trans (cong_symm (h j)) (H' j hj)⟩
end GlobalTheory.SW.Lev
