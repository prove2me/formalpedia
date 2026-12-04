-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.datF_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:16:04.132672+00:00
-- url     : https://prove2.me/submissions/59a8f7d1-6e06-4741-a849-be1a7eb368c6

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_0f.hex_20.Thm_GlobalTheory_Dict_SumFree_datF_eq
import Theorems.hex_f5.hex_94.Thm_GlobalTheory_Dict_SumFree_of_datF_ne
import Theorems.hex_0b.hex_52.Thm_GlobalTheory_Dict_SumFree_cong_of_le
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_f8.hex_c9.Thm_GlobalTheory_SW_Lev_cong_trans
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_SW_Lev_red_congr
import Theorems.hex_ad.hex_46.Thm_GlobalTheory_SW_RecSum_cong_symm
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_SW_RecSum_cong_trans
import Theorems.hex_9c.hex_07.Thm_GlobalTheory_SW_RecSum_red_congr
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)} {hn : r ≤ n} {y y' : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution {𝔍 : Ideal (𝓞 E)} (h𝔪 : D.𝔪 = 𝔐 * 𝔍) (h : ∀ k, Cong X D.𝔪 (y k) (y' k)) :
    datF D 𝔐 hn y = datF D 𝔐 hn y' := by
  have key : ∀ y y' : Matrix (Fin n) (Fin r) E, (∀ k, Cong X D.𝔪 (y k) (y' k)) →
      datF D 𝔐 hn y' ≠ 0 → datF D 𝔐 hn y = datF D 𝔐 hn y' := fun y y' h h0 => by
    obtain ⟨⟨κ, h1⟩, h2⟩ := of_datF_ne h0
    rw [datF_eq h1 h2, datF_eq (red_congr (fun i => h _) h1)
      fun k hk => cong_trans (cong_of_le (h𝔪 ▸ h k)) (h2 k hk)]
  by_cases h0 : datF D 𝔐 hn y' = 0
  · by_contra h1
    exact h1 (key y' y (fun k => cong_symm (h k)) (h0 ▸ h1)).symm
  · exact key y y' h h0
end GlobalTheory.Dict.SumFree
