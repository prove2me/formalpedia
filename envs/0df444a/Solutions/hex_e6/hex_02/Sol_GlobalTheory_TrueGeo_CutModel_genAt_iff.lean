-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.genAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:44:54.774178+00:00
-- url     : https://prove2.me/submissions/e375016b-3b4b-457b-824a-5ccdb534744b

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
omit [NumberField F]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution {Δ : Y.Dv} (h : Y.bpf Δ (Set.range w)) (x : Y.X) (k : Fin n) :
    GenAt Y w x k ↔ Δ.GeneratesAt x (w k) := by
  obtain ⟨_, ⟨j, rfl⟩, g, hg, hj⟩ := h.2 x
  have hr (l) : RegAt x (w l * g) := hg.regularAt_iff.1 (mem_sections.1 (h.mem _ ⟨l, rfl⟩) x)
  rw [hg.generatesAt_iff]
  constructor
  · rintro ⟨h0, hk⟩
    obtain ⟨a, ha⟩ := hk j
    obtain ⟨b, hb⟩ := hr k
    obtain ⟨u, hu, e⟩ := hj
    refine ⟨b, isUnit_of_mul_isUnit_right (x := a) ?_, hb⟩
    have : a * b = u := IsFractionRing.injective _ Y.Fn (by
      rw [map_mul, ha, hb, e, ← mul_assoc, div_mul_cancel₀ _ h0])
    rw [this]; exact hu
  · intro hk
    have h0 : w k ≠ 0 := left_ne_zero_of_mul hk.ne_zero
    refine ⟨h0, fun l => ?_⟩
    have := (hr l).mul hk.inv.regAt
    have hg0 : (g : Y.Fn) ≠ 0 := g.ne_zero
    rwa [← div_eq_mul_inv, mul_div_mul_right _ _ hg0] at this
end GlobalTheory.TrueGeo.CutModel
