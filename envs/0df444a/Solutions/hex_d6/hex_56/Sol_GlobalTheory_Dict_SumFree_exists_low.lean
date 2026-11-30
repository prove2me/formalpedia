-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.exists_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:29:28.971628+00:00
-- url     : https://prove2.me/submissions/9cdad917-07b0-4bfa-ab79-cadc1982e703

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_98.hex_61.Thm_GlobalTheory_Dict_SumFree_smul_tens
import Theorems.hex_d9.hex_28.Thm_GlobalTheory_Dict_SumFree_exists_one
import Theorems.hex_62.hex_6c.Thm_GlobalTheory_Dict_SumFree_smul_moved
import Theorems.hex_6a.hex_26.Thm_GlobalTheory_Dict_SumFree_conj_smul_sh
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_SW_RecSum_cop_level
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_SW_RecSum_tens_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}
variable (hM : (M : 𝓞 E) ∈ D.𝔪) (h𝔪 : D.𝔪 = 𝔐 * 𝔍) (hc : IsCoprime 𝔐 𝔍) (h0 : α ≠ 0)
  (hα : Ideal.span {α} = 𝔍 * 𝔞) (h𝔞 : IsCoprime 𝔞 (Ideal.span {(M : 𝓞 E)}))
  (hΛ : Λ ∈ Vset E n M) (hΛ' : Λ' ∈ Vset E n M) (hΛ'' : Λ'' ∈ Vset E n 1)
  (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
  (h1 : (𝔍 * conjI 𝔍) • Λ'' ≤ Λ') (h2 : (𝔍 * conjI 𝔍) • Λ' ≤ Λ'') (hL : L ∈ D.lats)
include hM h𝔪 h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (hy : y ∈ tens Λ'' (D.sh L)) :
    ∃ δ ∈ tens Λ'' ((Ideal.span {2} * conjI D.𝔪 * D.𝔪) • L), y - δ ∈ tens Λ' (D.sh L) := by
  have hJ : D.𝔪 ≤ 𝔍 := h𝔪 ▸ Ideal.mul_le_right
  obtain ⟨c, hc, hc', -⟩ := exists_one (cop_level D)
  refine ⟨(c : E) • (c : E) • y, ?_, ?_⟩
  · rw [Submodule.mul_smul]
    exact smul_tens hΛ'' hc (tens_mono _ conj_smul_sh (smul_tens hΛ'' (Ideal.mul_le_right hc) hy))
  · have := smul_moved (hJ hM) h0 hα h𝔞 hΛ hΛ' hΛ'' hm h1 ((1 + c) * (1 - c))
      (hJ (Ideal.mul_mem_left _ _ hc')) y hy
    convert this using 1
    push_cast
    rw [smul_smul]
    conv_lhs => rw [← one_smul E y, smul_smul, mul_one, ← sub_smul]
    congr 1
    ring
end GlobalTheory.Dict.SumFree
