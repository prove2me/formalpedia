-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.word_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:53.948438+00:00
-- url     : https://prove2.me/submissions/f6d3575b-5d08-4848-b969-033699cef92b

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_8c.hex_7a.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieAlg
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Theorems.hex_5c.hex_98.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_star
import Theorems.hex_77.hex_68.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tiedRel_invClosed
import Theorems.hex_64.hex_ef.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tied_mkP
import Theorems.hex_93.hex_0b.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_tiedOp_neg_sc
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_44.hex_d6.Thm_Formalism_FourierDecayAlt_P_Fr6_mGi
import Theorems.hex_ed.hex_74.Thm_Formalism_FourierDecayAlt_P_Fr9_mG
import Theorems.hex_dc.hex_2e.Thm_Formalism_FourierDecayAlt_P_Fr9_mGi
import Theorems.hex_0f.hex_3c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_bT
import Theorems.hex_36.hex_05.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_SRel_listProd
import Theorems.hex_2b.hex_5f.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_ofWord_rel
import Theorems.hex_6b.hex_00.Thm_Formalism_FourierDecayAlt_P_admissible_rec_of_admissible
import Theorems.hex_87.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m__a48552dddec1
import Theorems.hex_13.hex_31.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
import Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
import Theorems.hex_ab.hex_c7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_i_a463cf438c72
import Theorems.hex_3c.hex_99.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m__071036119794
import Theorems.hex_01.hex_75.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_b_8bb7912692ae
import Theorems.hex_b8.hex_76.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_bi_189708a67289
import Theorems.hex_99.hex_c8.Thm_P2M_Formalism_FourierDecayAlt_P_Fr8_m_i_b966c50babe5
import Theorems.hex_5f.hex_b9.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m__99f5b295c9de
import Theorems.hex_01.hex_a7.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_b_c2aaaddc0865
import Theorems.hex_29.hex_7c.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_bi_ff10c4ded450
import Theorems.hex_02.hex_fc.Thm_P2M_Formalism_FourierDecayAlt_P_Fr9_m_i_e9f2f11151ee


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
  {z z' : Fin (2 * P.r + P.k + 1) → ℂ} {π : Q.Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Q.Mx P.k P.r → (Wq →L[ℂ] Wq)}
omit [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {X : Q.ActualOps P.k P.r z z' π π'} {μ : Measure (Mt P.k P.r)}
    {L : R.LevelData (Q.Pr (Q.RadSp P.k P.r z z' π π')) P.r} {st : Fr.Start (Q.Pr (Q.RadSp P.k P.r z z' π π'))}
    {l0 : ℕ} (hD : P5.IsData P z z' π π' X μ L st l0)
    {τ : Q.RadSp P.k P.r z z' π π' →ₗ[ℂ] (M.Ty P → MA.SmQ P.r P.TT)} (hB : BaseTie X τ)
    {Lm : R.LevelData (MA.A P (MA.DQ P)) P.r} (hM : MA.IsModelLevel P (MA.DQ P) Lm) (hMs : Fr.IsStarLevel Lm)
    (hMst : Fr.IsLevelStart Lm (MA.startM P (MA.DQ P) l0))
    {S : Type} [Fintype S] [DecidableEq S] (w : List (Wd.Letter ℂ S)) (hw : Fr.admitted st w)
    (Φ : Q.RadSp P.k P.r z z' π π') (e : Wd.Ix S) :
    τ (P5.act ((Fr.ofWord L st w).F * P5.bTall L w) (Top.firstStateVector Φ) e) = MA.actA P (gM P l0 Lm w e) (τ Φ) := by
  obtain ⟨-, -, hA, hQ, hq, hinv, hSL, hst⟩ := hD
  obtain ⟨ap, -, ac, aci, -, -, aζ, aζi, aζb, aζbi, aG, aGi, -⟩ := hA
  obtain ⟨-, -, -, -, -, -, mζ, mζi, mζb, mζbi, mG, mGi, -⟩ := hM
  have hF : FnRel (intertwiningRelation τ) L Lm := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [aζ, mζ]; exact tied_mkP (hB.fn 0) (by rw [MA.zA, sc_star]; exact hB.fn 2)
    · rw [aζi, mζi]; exact tied_mkP (hB.fn 1) (by rw [MA.ziA, sc_star]; exact hB.fn 3)
    · rw [aζb, mζb]; exact tied_mkP (hB.fn 2) (by rw [MA.zbA, sc_star]; exact hB.fn 0)
    · rw [aζbi, mζbi]; exact tied_mkP (hB.fn 3) (by rw [MA.zbiA, sc_star]; exact hB.fn 1)
    · rw [aG, mG]; exact tied_mkP (hB.fn 4) (by rw [MA.ggA, sc_star]; exact hB.fn 4)
    · rw [aGi, mGi]; exact tied_mkP (hB.fn 5) (by rw [MA.ggiA, sc_star]; exact hB.fn 5)
  have hQQ : ∀ Y, star Y = Y →
      ((intertwiningRelation τ).mat (Fin 2)).r (st.QQ Y) ((MA.startM P (MA.DQ P) l0).QQ Y) := by
    intro Y hY
    obtain ⟨y, rfl⟩ : ∃ y : ℝ, Y = (y : ℂ) := ⟨Y.re, (Complex.conj_eq_iff_re.1 hY).symm⟩
    have one : ∀ a b, IsIntertwinedEndomorphism τ (st.QQ y a b).1 ((MA.startM P (MA.DQ P) l0).QQ y a b) := fun a b Φ => by
      rw [hQ]
      show τ (M.sgn P l0 • X.t (y : ℂ) a b Φ) = MA.actA P (M.sgn P l0 • MA.QQr P (MA.DQ P) (y : ℂ) a b) (τ Φ)
      rw [map_smul, act_smul, hB.t y a b]
    intro a b
    refine ⟨one a b, ?_⟩
    have h1 : star (st.QQ y a b) = st.QQ y b a := by
      have := congrFun (congrFun (hst.start.herm _ hY) b) a
      rwa [Matrix.conjTranspose_apply] at this
    have h2 : star ((MA.startM P (MA.DQ P) l0).QQ y a b) = (MA.startM P (MA.DQ P) l0).QQ y b a := by
      have := congrFun (congrFun (hMst.start.herm _ hY) b) a
      rwa [Matrix.conjTranspose_apply] at this
    rw [h1, h2]
    exact one b a
  have hrec := admissible_rec_of_admissible _ S _ L st w hw
  have hfr := (ofWord_rel (tiedRel_invClosed τ) hF hSL hMs hst hMst hq hinv hQQ w hrec).2
  have hsite : ∀ l, (intertwiningRelation τ).Site (P5.site L l) (MA.siteA P (MA.DQ P) l) := fun l => by
    refine ⟨?_, ?_, ?_⟩
    · show (intertwiningRelation τ).r (L.p l) (MA.pA P (MA.DQ P) l)
      rw [ap]
      exact tied_mkP (hB.op l 0) (by rw [MA.pA, sc_star]; exact tiedOp_neg_sc (hB.op l 3) rfl)
    · show (intertwiningRelation τ).r (L.c l) (MA.cA P (MA.DQ P) l)
      rw [ac]
      exact tied_mkP (hB.op l 1) (by rw [MA.cA, sc_star]; exact hB.op l 4)
    · show (intertwiningRelation τ).r (L.ci l) (MA.ciA P (MA.DQ P) l)
      rw [aci]
      exact tied_mkP (hB.op l 2) (by rw [MA.ciA, sc_star]; exact hB.op l 5)
  have hbT : ((intertwiningRelation τ).mat (Wd.Ix S)).r (P5.bTall L w)
      ((MA.sites P (MA.DQ P)).map fun σ => Wd.bT σ w).prod := by
    have e1 : ((MA.sites P (MA.DQ P)).map fun σ => Wd.bT σ w) =
        (List.finRange P.r).reverse.map fun l => Wd.bT (MA.siteA P (MA.DQ P) l) w := by
      simp [MA.sites, List.ofFn_eq_map, List.map_reverse, Function.comp_def]
    rw [e1]
    exact SRel.listProd _ fun l _ => SRel.bT (hsite l) w
  have hall := (SRel.mul _ hfr.F hbT e Wd.e1).1 Φ
  have eL : P5.act ((Fr.ofWord L st w).F * P5.bTall L w) (Top.firstStateVector Φ) e =
      (((Fr.ofWord L st w).F * P5.bTall L w) e Wd.e1).1 Φ := by
    unfold P5.act
    rw [Finset.sum_eq_single Wd.e1]
    · congr 1
      exact if_pos rfl
    · intro b _ hb
      have : Top.firstStateVector (S := S) Φ b = 0 := if_neg hb
      rw [this, map_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [eL, hall, Matrix.mul_apply]
  rfl
end Formalism.FourierDecayAlt.P.NormalFormRelations
