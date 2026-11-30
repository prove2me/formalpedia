-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.end_mem_Cv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:17.942174+00:00
-- url     : https://prove2.me/submissions/e8c3aa75-2ff8-4b4f-9067-310f0438dc2a

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_b5.hex_7e.Thm_GlobalTheory_RowLaw_CvEnd_isCv_along
import Theorems.hex_37.hex_63.Thm_GlobalTheory_RowLaw_CvEnd_matrixEnd_const
import Theorems.hex_aa.hex_55.Thm_GlobalTheory_RowLaw_CvEnd_lg_endP
import Theorems.hex_04.hex_56.Thm_GlobalTheory_RowLaw_CvEnd_subst_endP
import Theorems.hex_b6.hex_e2.Thm_GlobalTheory_RowLaw_CvEnd_defect_int
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_RowLaw_CvEnd_sg_smul
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_74.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_constantCoeff_sg
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd
open MvPowerSeries
variable {C : Type} [Field C]
namespace GlobalTheory.RowLaw.CvEnd
theorem _root_.solution : ∀ (C : Type) [Field C] (V : VF C) (d : ℕ) [NeZero d] (I : Fin 2 → Type) [∀ g, Fintype (I g)] (κ : Type) [Fintype κ] (X : RawChart C d I κ), RLaw X V → ∀ g (M M' : Matrix κ κ C) (s : JJ I g → C), IsEnd X V M M' → (∀ q, V.Ge 0 (s q)) → (∀ q, M'.mulVec (X.u (1 - g) q) = s q • X.u (1 - g) q) → ∀ a ∈ Cv X V g, ((fun i => ∑ j, M i j • a.1 j, fun q => s q • a.2 q) : ((κ → PowerSeries C) × (JJ I g → PowerSeries C))) ∈ Cv X V g := by
  intro C _ V d _ I _ κ _ X H g M M' s hE hs hu a ha
  obtain ⟨γ, lam, hγ, hlam, h1, h2⟩ := ha
  have hX : ∀ i : κ, constantCoeff (MvPowerSeries.X i : MvPowerSeries κ C) = 0 := fun i => constantCoeff_X i
  have hγ0 : ∀ i, constantCoeff (γ i : MvPowerSeries Unit C) = 0 := fun i => (hγ i).1
  have hΓ := hasSubst_of_constantCoeff_zero hγ0
  have hS := hasSubst_of_constantCoeff_zero (matrixEnd_const H M hX)
  have hsg := X.constantCoeff_sg (H.axes 0)
  have hK := isCv_along hγ (f := fun q : JJ I g =>
      subst (endP X M (MvPowerSeries.X : κ → MvPowerSeries κ C)) (X.sg (X.u (1 - g) q)) -
        X.sg (M'.mulVec (X.u (1 - g) q)))
    (fun q => by rw [map_sub, constantCoeff_subst_zero (matrixEnd_const H M hX) (hsg _), hsg, sub_self])
    (fun q => defect_int H hE (H.uint _ q))
  refine ⟨fun i => alongCv γ (endP X M MvPowerSeries.X i), fun q => s q • lam q + alongCv γ
      (subst (endP X M (MvPowerSeries.X : κ → MvPowerSeries κ C)) (X.sg (X.u (1 - g) q)) -
        X.sg (M'.mulVec (X.u (1 - g) q))), isCv_along hγ (matrixEnd_const H M hX) hE.1, fun q => ⟨?_, fun n => ?_⟩,
    fun i => ?_, fun q => ?_⟩
  · rw [map_add, (hK q).1, PowerSeries.constantCoeff_smul, (hlam q).1, smul_zero, add_zero]
  · rw [map_add, PowerSeries.coeff_smul]
    exact ((hs q).mul_int ((hlam q).2 n)).add ((hK q).2 n)
  · show _ = ∑ j, M i j • a.1 j
    simp only [← h1]
    unfold alongCv
    simp only [subst_endP H M hγ0]
    exact lg_endP H M hγ0 i
  · show s q • a.2 q = _
    beta_reduce
    rw [h2 q, hu q, sg_smul]
    unfold alongCv
    rw [subst_sub hΓ, subst_smul hΓ, subst_comp_subst_apply hS hΓ, smul_sub]
    abel
end GlobalTheory.RowLaw.CvEnd
