-- Prove2me | solution 1 for GlobalTheory.Dict.Stab.div_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:28.4905+00:00
-- url     : https://prove2.me/submissions/d837210c-3ca1-41bd-9f2f-1af76b00fbae

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_e9.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetFrameNeZero
import Theorems.hex_9d.hex_5c.Thm_GlobalTheory_SW_Lev_O_smul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Stab
open Matrix NumberField GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {D : SW.Level X} {𝔐 : Ideal (𝓞 E)}
namespace GlobalTheory.Dict.Stab
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) (hn : 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)}) {L : Lt E r}
    {b : 𝓞 E} (hb : b ∈ conjI 𝔐) {z : Fin r → E} (hz : z ∈ 𝔐 • L) : b • ((M : E)⁻¹) • z ∈ L := by
  have : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  refine Submodule.smul_induction_on hz (fun a ha l hl => ?_) fun x y hx hy => ?_
  · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hn ▸ Ideal.mul_mem_mul ha hb)
    have hc' : (c : E) * M = a * b := by exact_mod_cast congrArg (fun z : 𝓞 E => (z : E)) hc
    have e : b • ((M : E)⁻¹) • a • l = c • l := by
      rw [O_smul, O_smul, O_smul, smul_smul, smul_smul]
      congr 1
      field_simp
      linear_combination -hc'
    rw [e]; exact L.smul_mem _ hl
  · rw [smul_add, smul_add]; exact add_mem hx hy
end GlobalTheory.Dict.Stab
