-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.MemChart.cls_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:04.846653+00:00
-- url     : https://prove2.me/submissions/72f8a352-9d62-4d6c-960c-ae90e6ec1628

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_6d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMulStatement
import Definitions.hex_d9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryDiagonalBasePointLevelPrimeStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesEqIffReductionEqStatement
import Definitions.hex_d2.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnPointEqOfDecoAndCosetReductionStatement
import Definitions.hex_9d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCouplingCosetWithGivenReductionStatement
import Definitions.hex_14.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointDecoratedLatticeAllTwistsStatement
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Theorems.hex_2b.hex_df.Thm_GlobalTheory_Mem_Col2_MemChart_bar_ya_eq_iff
import Theorems.hex_9a.hex_01.Thm_GlobalTheory_Mem_Col2_MemChart_mem_chG
import Theorems.hex_42.hex_ee.Thm_GlobalTheory_Mem_Col2_MemChart_cl_rp
import Theorems.hex_34.hex_59.Thm_GlobalTheory_Mem_Col2_MemChart_cl_ya
import Theorems.hex_1f.hex_c3.Thm_GlobalTheory_Mem_Col2_MemChart_exists_ya
import Theorems.hex_32.hex_76.Thm_GlobalTheory_Mem_Col2_MemChart_ya_eq
import Theorems.hex_31.hex_c7.Thm_Formalism_L2_Col_rla_cls_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_ThetaConj_CjF_bar
import Theorems.hex_2e.hex_3d.Thm_GlobalTheory_ThetaConj_GalRel_bar
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.MemChart
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n} {β : Type} [Fintype β] [DecidableEq β]
  (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q) (p₀ : DecoF X.E n ST SG Q → Prop) (pref : β → PtY ST SG Q y → Prop)
variable [NeZero n] (hinj : ∀ q q' : PtY ST SG Q y, q.1.1.deco = q'.1.1.deco → bar q = bar q' → q = q')
include hinj
namespace GlobalTheory.Mem.Col2.MemChart
theorem _root_.solution (hsur : ∀ (q : PtY ST SG Q y) (d : DecoSet X.E n ST SG), ∃ q' : PtY ST SG Q y, q'.1.1.deco = d ∧ bar q' = bar q)
    (hnorm : ∀ b q q', bar q = bar q' →
      bar (rp Λ Θ p₀ pref ((stR Λ Θ p₀ pref).cl b q)) = bar (rp Λ Θ p₀ pref ((stR Λ Θ p₀ pref).cl b q')))
    (c₀ : (stR Λ Θ p₀ pref).Cl) (p : (stR Λ Θ p₀ pref).Cl → Prop)
    (hp : ∀ c, p c ↔ c.1 = c₀.1 ∧ bar (rp Λ Θ p₀ pref c) = bar (rp Λ Θ p₀ pref c₀)) :
    Function.Bijective fun c : {c // p c} =>
      decoCls n ST SG (chG (Λ c₀.1) (bar (rp Λ Θ p₀ pref c₀))) (rp Λ Θ p₀ pref c.1).1.1.deco := by
  constructor
  · rintro ⟨c, h⟩ ⟨c', h'⟩ e
    obtain ⟨h1, h2⟩ := (hp c).1 h
    obtain ⟨h1', h2'⟩ := (hp c').1 h'
    apply Subtype.ext
    show c = c'
    have e1 : decoCls n ST SG (chG (Λ c₀.1) (bar (rp Λ Θ p₀ pref c₀))) (rp Λ Θ p₀ pref c).1.1.deco =
      decoCls n ST SG (chG (Λ c₀.1) (bar (rp Λ Θ p₀ pref c₀))) (rp Λ Θ p₀ pref c').1.1.deco := e
    rw [← h2'] at e1 h2
    obtain ⟨g, hg⟩ := (rla_cls_eq n ST SG _).1 e1
    have e2 := ya_eq hinj (Λ c₀.1) (Θ c₀.1) _ _ h2 g hg
    have e3 := cl_ya Λ Θ p₀ pref c₀.1 (g.1, ⟨g.2.1, chG_le _ _ g.2.2⟩, 1) (rp Λ Θ p₀ pref c')
    rw [e2] at e3
    have e4 := cl_rp Λ Θ p₀ pref c
    have e5 := cl_rp Λ Θ p₀ pref c'
    have t : ∀ b b' : β, b = b' → ∀ q : PtY ST SG Q y, (stR Λ Θ p₀ pref).cl b q = (stR Λ Θ p₀ pref).cl b' q := by
      rintro b _ rfl q
      rfl
    exact e4.symm.trans ((t _ _ h1 _).trans (e3.trans ((t _ _ h1' _).symm.trans e5)))
  · intro z
    induction z using Quotient.inductionOn' with
    | h d =>
      obtain ⟨q, h1, h2⟩ := hsur (rp Λ Θ p₀ pref c₀) d
      have h3 := hnorm c₀.1 _ _ h2
      rw [cl_rp] at h3
      refine ⟨⟨(stR Λ Θ p₀ pref).cl c₀.1 q, (hp _).2 ⟨rfl, h3⟩⟩, ?_⟩
      obtain ⟨g, hg⟩ := exists_ya Λ Θ p₀ pref c₀.1 q
      rw [hg, ← h2, bar_ya_eq_iff, h2] at h3
      refine (rla_cls_eq n ST SG _).2 ⟨(g.1, ⟨g.2.1.1, mem_chG.2 ⟨g.2.1.2, h3⟩⟩), ?_⟩
      show _ = (rp Λ Θ p₀ pref ((stR Λ Θ p₀ pref).cl c₀.1 q)).1.1.deco
      rw [hg, ← h1]
      rfl
end GlobalTheory.Mem.Col2.MemChart
