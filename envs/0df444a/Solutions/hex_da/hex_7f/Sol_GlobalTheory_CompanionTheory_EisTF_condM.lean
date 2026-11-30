-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisTF.condM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:01:01.717359+00:00
-- url     : https://prove2.me/submissions/64ec18a3-434f-4b69-b9c3-ef0329ba2fc4

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_6d.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastFiniteAdeleApply
import Theorems.hex_b8.hex_7a.Thm_GlobalTheory_CompanionTheory_EisTF_natCast_finiteAdele_apply
import Theorems.hex_19.hex_c8.Thm_GlobalTheory_CompanionTheory_EisTF_valued_prod_le
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_98.hex_aa.Thm_GroundTheory_Global_IdeleGroup_continuous_ofFinite
import Theorems.hex_c9.hex_d5.Thm_GroundTheory_Global_IdeleGroup_exists_finiteLevel_le_ker_circle
import Theorems.hex_01.hex_09.Thm_GroundTheory_Global_IdeleGroup_mem_finiteLevel
import Theorems.hex_bb.hex_4f.Thm_GroundTheory_Global_mem_finiteIntegralUnits
import Theorems.hex_f8.hex_e1.Thm_GroundTheory_Global_mem_integralFiniteAdeles
import Theorems.hex_24.hex_cb.Thm_GroundTheory_Global_mem_unitsLevel
import Theorems.hex_9b.hex_48.Thm_GroundTheory_Global_unitsLevel_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.RgEis PositivityTheory.RgEis.TF
open WithZero Multiplicative
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.EisTF
theorem _root_.solution : CondM := by
  intro k _ _ ω
  let χ : (FiniteAdeleRing (𝓞 k) k)ˣ →* Circle := ω.toIdele.comp ofFinite
  have hχ : Continuous χ := ω.continuous_toIdele.comp continuous_ofFinite
  obtain ⟨S, n, -, h0, hker⟩ := exists_finiteLevel_le_ker_circle χ hχ
  refine ⟨∏ v ∈ S, Ideal.absNorm v.asIdeal ^ n v, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ ?_
    exact fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  · rintro u hu ⟨y, hy, huy⟩
    have hmem : u ∈ finiteLevel n := by
      refine mem_finiteLevel.2 fun v => ?_
      have hz : finiteComponent v u ∈ unitsLevel (K := k) v 0 := by
        rw [unitsLevel_zero, Submonoid.mem_units_iff]
        exact (mem_finiteIntegralUnits k).1 hu v
      by_cases hv : v ∈ S
      · refine mem_unitsLevel.2 ⟨(mem_unitsLevel.1 hz).1, ?_⟩
        have hyv : Valued.v (y v) ≤ 1 := mem_integralFiniteAdeles.1 hy v
        have huv : ((u : FiniteAdeleRing (𝓞 k) k) v) - 1 =
            ((∏ w ∈ S, Ideal.absNorm w.asIdeal ^ n w : ℕ) : v.adicCompletion k) * y v := by
          have := congrArg (fun x : FiniteAdeleRing (𝓞 k) k => x v) huy
          rw [← natCast_finiteAdele_apply]
          exact this
        rw [coe_finiteComponent, huv, map_mul]
        calc _ ≤ Valued.v ((∏ w ∈ S, Ideal.absNorm w.asIdeal ^ n w : ℕ) : v.adicCompletion k) * 1 :=
              mul_le_mul_right hyv _
          _ ≤ _ := by rw [mul_one]; exact valued_prod_le S n hv
      · rw [h0 v hv]
        exact hz
    exact MonoidHom.mem_ker.1 (hker hmem)
end GlobalTheory.CompanionTheory.EisTF
