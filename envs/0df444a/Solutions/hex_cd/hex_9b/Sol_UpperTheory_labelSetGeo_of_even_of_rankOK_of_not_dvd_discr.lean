-- Prove2me | solution 1 for UpperTheory.labelSetGeo_of_even_of_rankOK_of_not_dvd_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:02:54.220674+00:00
-- url     : https://prove2.me/submissions/99d6d6cd-4429-4f94-af7f-0195cc327101

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_73.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionNondegenerateModMaximalIdealIntegralCStatement
import Definitions.hex_9f.hex_47.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfLabelSetArith
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetEvOfGeoOfNotDvdDiscr
import Definitions.hex_fc.hex_82.Def_Development_AutomorphicArithmetic_OrbitLabellings_BlkMemSSelfConjugatePlacesOfCMDatum
import Definitions.hex_fd.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ValBlocksSOfBlkMemS
import Definitions.hex_ab.hex_27.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_62.hex_56.Thm_Formalism_L2_FormalSeriesBounds_Agr_trans
import Theorems.hex_67.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_trans
import Theorems.hex_e6.hex_34.Thm_Formalism_L2_FormalSeriesBounds_RF_valO_self
import Theorems.hex_ef.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_SelfConjugateGermZero_germ_zero_self_conjugate
import Theorems.hex_84.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VS_Cg_trans
import Theorems.hex_f7.hex_f4.Thm_Formalism_L2_FormalSeriesBounds_axesSelf_holds
import Theorems.hex_e4.hex_50.Thm_Formalism_L2_FormalSeriesBounds_cEqSelf_holds
import Theorems.hex_49.hex_96.Thm_Formalism_L2_FormalSeriesBounds_cartesian_self_conj_of_stability
import Theorems.hex_2b.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_descent_holds
import Theorems.hex_84.hex_e3.Thm_Formalism_L2_FormalSeriesBounds_germLiftSelf_holds
import Theorems.hex_36.hex_47.Thm_Formalism_L2_FormalSeriesBounds_hStabSelf_holds
import Theorems.hex_1b.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_independence_bound_self_conjugate
import Theorems.hex_91.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_ptSelf_holds
import Theorems.hex_5d.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_charts_of_nondegenerate
import Theorems.hex_1f.hex_46.Thm_Formalism_L2_FormalSeriesBounds_rank_maximal_self_unconditional
import Theorems.hex_a3.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_selfSep_ofLab
import Theorems.hex_5a.hex_07.Thm_Formalism_L2_FormalSeriesBounds_unitSelf_holds
import Theorems.hex_f9.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_self_of_unit_germ
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b3.hex_56.Thm_GlobalTheory_QuadDeriv_hUp
import Theorems.hex_ad.hex_01.Thm_GlobalTheory_T_biextension_nondegenerate_mod_maximalIdeal_integral_chart
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_23.hex_93.Thm_UpperTheory_blkMemS_selfConjugate_places_of_CMDatum
import Theorems.hex_a3.hex_d1.Thm_UpperTheory_labelSetGeo_of_labelSetArith
import Theorems.hex_8d.hex_93.Thm_UpperTheory_labelSet_ev_of_geo_of_not_dvd_discr
import Theorems.hex_8f.hex_52.Thm_UpperTheory_valBlocksS_of_blkMemS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.RF UpperTheory.G2 NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace UpperTheory
theorem _root_.solution :
    (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) →
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H)
    (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) →
    ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C)
    (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y →
    y.IsAlg →
    ∀ (Orb : Type) [Fintype Orb] (d : ℕ) [NeZero d] (lab : Formalism.L2.FormalSeriesBounds.LabS E C Orb d) (ha : LabSArith V io ι lab),
    ¬ (V.l : ℤ) ∣ NumberField.discr E → Even d → lab.RankOK Dw → (∀ o s, lab.big o 0 s ↔ Even s.val) → lab.j' < lab.n →
    ∀ (a : (E →+* ℂ) × ℕ → ℕ) (ga : Orb → ZMod d → ℕ → ℕ),
    (∀ o s k', ga o s k' ≠ 0 → 1 ≤ k' ∧ k' ≤ Dw.mult (lab.tau o s)) → WtTieS Dw.mult lab.tau ga (fun τ i => a (τ, i)) →
    ∀ (nW : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW →
    ∃ (X : ∀ o, RowData C V d (fun _ => lab.II Dw o) (JJ fun _ => lab.II Dw o)) (F : ∀ o, RF.Flag (X o)),
      (∀ o, (X o).n = lab.n ∧ (X o).m = lab.j + lab.j' ∧ (X o).Alt ∧ ∀ s, (X o).rkF 0 s = Dw.mult (lab.tau o s)) ∧
      ValBlocksS lab.hd X F nW ga ν := by
  intro hUp E _ _ _ H Dw lv Xo c _ hstar T io y C3 C _ _ V ι hι k Y hY halg Orb _ d _ lab ha hdisc hev hr hbig hj
    a ga hsupp htie nW ν hν
  have hg : LabSGeo C3 ι Y lab := UpperTheory.labelSetGeo_of_labelSetArith E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY Orb d lab ha
  have hR2 : RankMaximalSelfCharts Xo c := rank_maximal_self_charts_of_nondegenerate Xo c rank_maximal_self_unconditional (GlobalTheory.T.biextension_nondegenerate_mod_maximalIdeal_integral_chart E H Dw lv Xo c)
  have hCart : CartSelfSt := cartesian_self_conj_of_stability ptSelf_holds hStabSelf_holds
  have Hy : ∀ o, (Y.rawSelf (selfOfLab ha hg o)).Hyps V := fun o =>
    { charZero := inferInstance
      algClosed := Y.algClosed
      l_odd := Y.l_odd
      k_unit := Y.k_unit
      cartH := hCart C V (𝓞 E) _ Y d _ (selfOfLab ha hg o)
      rank := rankHyp_ofLabS ha hg hr o
      axes := axesSelf_holds C V (𝓞 E) _ Y d _ (selfOfLab ha hg o)
      G0 := SelfConjugateGermZero.germ_zero_self_conjugate C V (𝓞 E) _ Y d _ (selfOfLab ha hg o) _
      CEq := cEqSelf_holds C V (𝓞 E) _ Y d _ (selfOfLab ha hg o) (rankHyp_ofLabS ha hg hr o) _
      R1 := independence_bound_self_conjugate C V (𝓞 E) _ Y d _ (selfOfLab ha hg o) (rankHyp_ofLabS ha hg hr o) _
        (hR2 hstar T io y C3 C V ι hι k Y hY Orb d lab ha hg hr o _)
      R2 := hR2 hstar T io y C3 C V ι hι k Y hY Orb d lab ha hg hr o _
      CH := UpperTheory.labelSet_ev_of_geo_of_not_dvd_discr hUp E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY halg Orb d lab ha hg hdisc hev hr hbig o _ }
  have hty : ∀ o (g : Fin 2) (x : lab.II Dw o),
      ((rdS Y (selfOfLab ha hg) Hy o).G g).ty (Sum.inl x) = if g = 0 then x.1 else x.1 + lab.hd := fun _ _ _ => rfl
  have hrk : ∀ o g t, (rdS Y (selfOfLab ha hg) Hy o).rkF g t = Dw.mult (lab.tau o (idxS lab.hd g t)) :=
    fun o g t => rkF_sigmaS (m := fun s => Dw.mult (lab.tau o s)) lab.hd _ (hty o) g t
  have hrk0 : ∀ o s, (rdS Y (selfOfLab ha hg) Hy o).rkF 0 s = Dw.mult (lab.tau o s) := fun o s => hrk o 0 s
  have hrk1 : ∀ o s, (rdS Y (selfOfLab ha hg) Hy o).rkF 1 (s + lab.hd) = (rdS Y (selfOfLab ha hg) Hy o).rkF 0 s := by
    intro o s
    rw [hrk0, hrk]
    have e : idxS lab.hd 1 (s + lab.hd) = s := by
      unfold idxS
      rw [if_neg (by decide), add_sub_cancel_right]
    rw [e]
  have hA : ∀ o, (rdS Y (selfOfLab ha hg) Hy o).Alt := fun o => ⟨hev, hbig o⟩
  have hsupp' : ∀ o s k', ga o s k' ≠ 0 → 1 ≤ k' ∧ k' ≤ (rdS Y (selfOfLab ha hg) Hy o).rkF 0 s := by
    intro o s k' h
    rw [hrk0]
    exact hsupp o s k' h
  refine ⟨fun o => rdS Y (selfOfLab ha hg) Hy o,
    fun o => stdFlagS (m := fun s => Dw.mult (lab.tau o s)) lab.hd _ (hty o),
    fun o => ⟨rfl, rfl, hA o, hrk0 o⟩, ?_⟩
  exact UpperTheory.valBlocksS_of_blkMemS C V d lab.hd ha.hd_two Orb _ _ _ (nW / 2) _ ν
    (RF.valO_self Y (selfOfLab ha hg) Hy (chartLetterSystem C3 V ι a) nW ν
      (hν.trans (descent_holds Xo c T io y C3 C V ι hι k Y hY a nW)) (selfSep_ofLab ha hg)
      (valuation_eq_self_of_unit_germ Y _ _ _ nW (unitSelf_holds Y _) (germLiftSelf_holds Y _ _)) (pairColsS nW))
    _ nW (by omega) ga
    (UpperTheory.blkMemS_selfConjugate_places_of_CMDatum E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY Orb d lab ha hg Hy a (nW / 2) nW (pairColsS nW) _ ga
      (fun _ _ _ _ => rfl) hA hj hsupp' htie)
    hA (fun _ => hj) hrk1 (fun o s k' h => (hsupp' o s k' h).2)
end UpperTheory
