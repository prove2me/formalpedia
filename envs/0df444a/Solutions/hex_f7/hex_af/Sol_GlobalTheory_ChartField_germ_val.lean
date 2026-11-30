-- Prove2me | solution 1 for GlobalTheory.ChartField.germ_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:26:04.150399+00:00
-- url     : https://prove2.me/submissions/e5cc9a1e-7e02-4be9-886c-e47ccc7e90c2

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SvalValueAt
import Theorems.hex_77.hex_19.Thm_GlobalTheory_ChartField_sval_valueAt
import Theorems.hex_68.hex_70.Thm_GlobalTheory_ChartField_sval_pull
import Theorems.hex_6b.hex_3c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psIn
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_FrameBiextId_jQ_psJet
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_40.hex_15.Thm_GlobalTheory_FrameBiextId_val_peG
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.ChartField
variable {S : Type} [CommRing S] {d : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {x0 : Sp S ⟶ X0} {x x' : ∀ m, jOG x0 d m 1 ⟶ t.G}
namespace GlobalTheory.ChartField
theorem _root_.solution {G : FGLaw S d} (A : Germ.OAct (𝓞 E) G) {e : ∀ m, FrTyG t x0 d x m} {wP : PrimTyG t} {k : ℕ}
    {F : LB.Sec (LPow t.G t.PP.L k (Over.mk x0))} {f : PS S 1 d} (h : IsGermG t x0 d x A.act e wP k F f)
    {m n : ℕ} {y : (jOG x0 d m n).left} {J} (hJ : Good t.PP.L y J) (u : Q S d n) :
    sval (φ := fun _ : Fin 1 => (snd (Over.mk x0) t.G).left) (ε := fun _ => (k : ℤ)) F
        (lift (jBaseG x0 d m n) (PP m x u)).left y J =
      VV m y (sb ![u] f) * ((val wP (PP m x u).left y J * ee x e y J u (ac (AQ A H.w0) u)) ^ k).val := by
  obtain ⟨F', τ, h1, h2, h3⟩ := h m
  have v := sval_valueAt h3 (Formalism.L2.Pj.homAt x0 (jQ m ![u])).left hJ
  rw [sval_pull h1 _ hJ] at v
  have e1 : ((Formalism.L2.Pj.homAt x0 (jQ m ![u])).left ≫ (ptSecT t.G (x m)).left) ≫ (jBaseG x0 d m 1 ▷ t.G).left =
      (lift (jBaseG x0 d m n) (PP m x u)).left := by
    rw [← Over.comp_left, ← Over.comp_left]
    congr 1
    ext1
    · simp only [Category.assoc, whiskerRight_fst, ptSecT, lift_fst_assoc, Category.id_comp, lift_fst]
      exact Over.OverMorphism.ext (spMap_comp_alg _)
    · simp only [Category.assoc, whiskerRight_snd, ptSecT, lift_snd, PP]
  rw [e1] at v
  have e₀ := val_peG x hJ e ![u] ![fun j => MvPolynomial.X ((0 : Fin 1), j), fun j => psIn d m ![0] (A.act H.w0 j)]
    (gen 0) (ac (AQ A H.w0) (gen 0)) (by rintro ⟨l, j⟩; fin_cases l; exacts [hX 0 j, hA _ 0 j])
    (by rintro ⟨l, j⟩; fin_cases l; exacts [MvPolynomial.constantCoeff_X _ _, (cc_psIn d m _ _).trans (A.const _ j)])
  rw [sq_ac, sq_gen] at e₀
  refine v.trans (congrArg₂ (· * ·) ?_ (congrArg Units.val ((val_corr hJ h2 _).trans ((map_pow _ _ _).trans
    (congrArg (· ^ k) ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_pull hJ _ _ _) e₀)))))))
  rw [VV, ← jQ_psJet]
  refine Eq.trans ?_ (cst_comp (𝟙 _) (jQ m ![u] : Jet S (Fin 1 × Fin d) m →+* Jet S (Fin n × Fin d) m) y _)
  rw [Category.id_comp]; rfl
end GlobalTheory.ChartField
