-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.cong_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:17.933534+00:00
-- url     : https://prove2.me/submissions/228887e2-9555-43e9-81e8-3f5e279092a5

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff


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
theorem _root_.solution {𝔪 : Ideal (𝓞 E)} {u v u' v' : Fin r → E} (h : Cong X 𝔪 u v)
    (h' : Cong X 𝔪 u' v') : Cong X 𝔪 (u - u') (v - v') := by
  rw [Lev.cong_iff, sub_sub_sub_comm]
  exact sub_mem (Lev.cong_iff.1 h) (Lev.cong_iff.1 h')
end GlobalTheory.Dict.SumFree
