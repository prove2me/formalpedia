-- Prove2me | solution 1 for UnitaryProducts.PaperProof.crossing_leakage_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:17.428829+00:00
-- url     : https://prove2.me/submissions/00639661-9c04-45d8-8a38-597edc81a085

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_b2.hex_62.Def_UnitaryProducts_PaperProof_Crossings
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology
open Set Real Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b e : ℕ → ℝ}
    (ha : ∀ T, 0 ≤ a T) (hbound : ∀ᶠ T in atTop, a T ≤ b T + e T)
    (hb : Tendsto b atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have hsum : Tendsto (fun T ↦ b T + e T) atTop (𝓝 0) := by
    simpa only [zero_add] using hb.add he
  exact squeeze_zero' (Eventually.of_forall ha) hbound hsum
end UnitaryProducts.PaperProof
