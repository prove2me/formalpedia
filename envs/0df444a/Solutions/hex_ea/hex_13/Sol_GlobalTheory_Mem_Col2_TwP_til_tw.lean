-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TwP.til_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T12:18:20.487414+00:00
-- url     : https://prove2.me/submissions/9881169d-3b53-4346-b0a1-414ae83b7100

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Theorems.hex_cb.hex_f1.Thm_GlobalTheory_Mem_Col2_TwP_extM_mul_incl
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_Mem_Col2_TwP_extM_mulVec_fix
import Theorems.hex_86.hex_88.Thm_GlobalTheory_Mem_Col2_TwP_eq_extM_of_laws
import Theorems.hex_9e.hex_fb.Thm_GlobalTheory_Mem_Col2_TwP_exists_ka_tw
import Theorems.hex_cf.hex_c0.Thm_GlobalTheory_Mem_Col2_TwP_til_lat_eq_tw
import Theorems.hex_09.hex_08.Thm_GlobalTheory_Mem_Col2_TwP_til_fv_eq_tw
import Theorems.hex_90.hex_9e.Thm_Formalism_ELL_FormalGroupCubeJets_chain
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b6.hex_b4.Thm_Formalism_L2_Forms_eYS_end
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_97.hex_3c.Thm_Formalism_L2_Th1_B_Jets_chain
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0a.hex_20.Thm_GlobalTheory_Mem_Base_fields_embC
import Theorems.hex_f6.hex_1a.Thm_GlobalTheory_Mem_Col2_TilX_eq_extM_of_ext
import Theorems.hex_94.hex_17.Thm_GlobalTheory_Mem_Col2_TilX_frMul_inv_eq
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_Mem_Col2_TilX_hermitianForm_lastCoordinateUniformizerVector_self
import Theorems.hex_4c.hex_5c.Thm_GlobalTheory_Mem_Col2_TilX_iXm_apply
import Theorems.hex_0a.hex_28.Thm_GlobalTheory_Mem_Col2_TilX_lastCoordinateUniformizerVector_eq_single
import Theorems.hex_36.hex_b5.Thm_GlobalTheory_Mem_Col2_TilX_lastCoordinateUniformizerVector_spans_orthogonal_line
import Theorems.hex_ed.hex_de.Thm_GlobalTheory_Mem_Col2_trFr_apply
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_21.hex_71.Thm_GlobalTheory_T_trueColumn_spaces_standard_in_frameCoords
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwP
open GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Col2.TwP
theorem _root_.solution (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) {l0 : I.Law0 l} {inQ : I.ι → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop} {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)}
    {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)} {T : Formalism.L2.Herm.TwChTied (I.rec7 l Z) inQ} {J : Formalism.L2.Herm.TwChJointS T H}
    {W : TwFormsTiedS (I.rec7 l Z) (I.tw l l0 Z) T J F} {Lv : SymmetricTwistedLevelData W}
    (hF : ∀ u, I.StdF l Z u (F u) ∧ I.StdLvC l Z u (F u)) (hW : I.StdW l Z l0 W) (hLv : I.StdLv l Z l0 Lv)
    (u : B.Word) (a : I.ι) (ha : a ≠ I.mu0) (h1 : 1 ≤ B.R.m)
    (K : ClassesAtPrimes (I.fm l u a) (badQ (I.rec7 l Z) (T.Q a)))
    (hK : I.ReadsP a K.lev.Lb K.lev.U K.lev.chi (fun c => (K.y c).1) K.lat fun c s => (K.stabI c s).1)
    {k : T.Ch u a B.R.m → GA B (B.R.N B.R.m)}
    (hR : I.Reads u a B.R.m (T.chOf u a B.R.m) (fun β => (W.ch u a ha B.R.m h1 le_rfl β).lev.Lb)
      (fun β => (W.ch u a ha B.R.m h1 le_rfl β).lev.U) (fun β => (W.ch u a ha B.R.m h1 le_rfl β).lev.chi)
      (fun c => ((W.ch u a ha B.R.m h1 le_rfl (T.chOf u a B.R.m c)).y ⟨c, rfl⟩).1)
      (fun c s => ((W.ch u a ha B.R.m h1 le_rfl (T.chOf u a B.R.m c)).stabI ⟨c, rfl⟩ s).1) k)
    (hT : ∀ β (d : XPt (B.primes X) B.R I.sel (I.tup a)) (g' : GA B (B.R.N B.R.m - 1)) (g : GA B (B.R.N B.R.m)), PtOf g' d →
        IsExt (I.rec7 l Z) (z0 X u) (inclE (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F)) g'.1 g.1 →
        PtOf (g * k β) (tilF I.sel (I.tup a) u d)) :
    ∃ Tl : SymmetricTwistedTiltedData Lv u a ha h1 K, Tl.z0 = TC.z0 X u ∧
      ∀ (φ : (I.chain l u a).cls B.R.m → (I.chain l u a).Y B.R.m → ℂ) c s s',
        IsTr (atInf (Formalism.L2.Forms.embT (I.rec7 l Z)) (Tl.ga c).1.1) (twYS T F u a B.R.m le_rfl s') (twYS T F u a B.R.m le_rfl s) →
        (I.per l u a).evz φ c s =
          ((((W.ch u a ha B.R.m h1 le_rfl (T.chOf u a B.R.m ((I.fm l u a).til c))).lev.chi (Tl.ka c))⁻¹ : ℂˣ) : ℂ) *
            φ ((I.fm l u a).til c) s' := by
  obtain ⟨-, -, hiX, hsp⟩ := GlobalTheory.T.trueColumn_spaces_standard_in_frameCoords I hI hP l Z
  obtain ⟨hg, -, hsu⟩ := hsp B.R.m le_rfl
  have hcls := (hsu u a).1
  have hN := N_m_succ B.R
  have hPr := (base_fields_primes_ok B X).2.1
  have hga : ∀ c, (I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c)) ∈
      UJ (sigD (I.rec7 l Z) : (I.rec7 l Z).host.E →+* (I.rec7 l Z).host.E) (gramN (I.rec7 l Z) B.R.m le_rfl) := by
    intro c
    rw [hg]
    show cT _ _ * 1 * _ = 1
    rw [mul_one]
    exact ((l.ch u a).step B.R.m).unit _ _
  have hpi0 : ((X.piT u : 𝓞 B.host.E) : B.host.E) ≠ 0 := by
    intro h0
    have h1 : X.piT u = 0 := RingOfIntegers.ext h0
    have h2 := hPr.piT_norm u
    have h3 : (B.primes X).piT u = 0 := h1
    rw [h3, zero_mul] at h2
    exact (hPr.T_prime u).ne_zero (by exact_mod_cast h2.symm)
  have hext : ∀ (R' : Type) [CommRing R'] (φ : (I.rec7 l Z).host.E →+* R') (g' : Matrix (Fin (B.R.N B.R.m - 1)) (Fin (B.R.N B.R.m - 1)) R'),
      IsExt (I.rec7 l Z) (z0 X u) φ g' (extM hN g') := by
    intro R' _ φ g'
    refine ⟨extM_mul_incl hN g' _ fun b j => ?_, extM_mulVec_fix hN g' _ fun b hb => ?_⟩
    · refine (congrArg φ (TilX.iXm_apply hiX hN b j)).trans ?_
      by_cases h : b = Br.iC hN j
      · rw [if_pos h]
        exact (congrArg φ (if_pos h)).trans φ.map_one
      · rw [if_neg h]
        exact (congrArg φ (if_neg h)).trans φ.map_zero
    · show φ (TC.z0 X u b) = 0
      have e : TC.z0 X u = z0v B X u := rfl
      rw [e, lastCoordinateUniformizerVector_eq_single, Pi.single_eq_of_ne hb]
      exact φ.map_zero
  have hka := fun c => exists_ka_tw I u a hR c (y' := (K.y c).1)
    (hT _ _ _ _ (hK.pt c) (hext _ _ _))
  choose ka hka1 hka2 using hka
  have hsu' : ∀ c, latCrd (I.rec7 l Z) B.R.m le_rfl (T.lat u a B.R.m c) = ((I.stp u a B.R.m).rep c).1.1.deco.1.L := fun c => by
    rw [hW.lat u a B.R.m]
    exact hcls c
  have hres : (W.atT u a).res (F u).atT = I.resT l u a := funext fun v => RingHom.ext (hW.eFv u a v)
  have hgamX : ∀ c (s : (I.stX a).Stab c), (((I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.perIn u a).ext c.1 s.1) : GL _ _) : Matrix _ _ _) =
      extM hN (((I.stX a).gam c.1 s.1 : GL _ _) : Matrix _ _ _) := fun c s =>
    eq_extM_of_laws hN _ _ (fun x => (l.per u a).gam_ini c.1 s.1 x) (fun x => (l.per u a).gam_last c.1 s.1 x)
  let Tl : SymmetricTwistedTiltedData Lv u a ha h1 K :=
    { z0 := z0v B X u
      lastCoordinateUniformizerVector_spans_orthogonal_line := TilX.lastCoordinateUniformizerVector_spans_orthogonal_line I l Z hg hiX u
      hermitianForm_lastCoordinateUniformizerVector_self := TilX.hermitianForm_lastCoordinateUniformizerVector_self I l Z hg u
      ga := fun c => ⟨_, hga c⟩
      til_lat := fun c => (congrArg (Formalism.L2.Forms.mulLat _) (hsu' ((I.perIn u a).tilC c))).trans
          ((til_lat_eq_tw I hI l Z hiX u a c).trans (by rw [hK.lat c]; rfl))
      til_fv := fun v c x r hr => (til_fv_eq_tw I hI l Z hg u a hsu' (Lv.lv u a ha B.R.m h1 le_rfl) hres
        (hLv u a ha B.R.m h1 le_rfl).1 v c x r hr)
      stabMap := fun c s => by
        have e1 := hK.stab c s
        have e2 := hR.stab ((I.perIn u a).tilC c) ((I.perIn u a).stabMap (l.per u a) c s)
        have e3 : ((I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.perIn u a).stabMap (l.per u a) c s).1 : GL _ _) =
            ((I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c)))⁻¹ *
              (I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.perIn u a).ext c.1 s.1) *
              (I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c)) := by
          show (I.stp u a B.R.m).gam (I.perIn u a).b0 (((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))⁻¹ *
            (I.perIn u a).ext c.1 s.1 * (I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c)) = _
          rw [_root_.map_mul, _root_.map_mul, _root_.map_inv]
        have e4 : ∀ (A M : GL (Fin (B.R.N B.R.m)) B.host.E), A.1 * (A⁻¹ * M * A).1 * (A⁻¹).1 = M.1 := by
          intro A M
          rw [← Units.val_mul, ← Units.val_mul]
          congr 1
          group
        have e5 := hext B.host.E (RingHom.id _) ((I.stX a).gam c.1 s.1).1
        have e6 := hgamX c s
        have e7 : ((K.stabI c s).1).1 = ((I.stX a).gam c.1 s.1).1 := congrArg Units.val e1
        have e8 := congrArg (fun M : GL (Fin (B.R.N B.R.m)) B.host.E =>
          ((I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))).1 * M.1 *
            (((I.stp u a B.R.m).gam (I.perIn u a).b0 ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c)))⁻¹).1) (e2.trans e3)
        exact Eq.mpr (congrArg₂ (fun p q => IsExt (I.rec7 l Z) (z0v B X u) (RingHom.id _) p q) e7 (e8.trans ((e4 _ _).trans e6))) e5
      ka := ka
      til_ad := fun c g hg' => by
        have e : g.1 = extM hN (K.y c).1.1 := by
          refine TilX.eq_extM_of_ext hN (inclE (F := B.host.F) (FiniteAdeleRing (𝓞 B.host.F) B.host.F)) hpi0
            (TilX.iXm_apply hiX hN) hg'.1 ?_
          have h2 := hg'.2
          rw [show (z0v B X u) = _ from lastCoordinateUniformizerVector_eq_single u] at h2
          exact h2
        have e' : g = extGL hN (K.y c).1 := Units.ext e
        rw [e']
        exact hka1 c }
  refine ⟨Tl, rfl, ?_⟩
  intro φ c s s' hs
  have hyS : ∀ s, (twYS T F u a B.R.m le_rfl s).1 = s.1 := fun s => by
    have e := congrArg (fun f => Equiv.symm f s) (hW.eY u a B.R.m le_rfl)
    refine (congrArg (fun y => (eYS (F u) B.R.m le_rfl y).1) e).trans ?_
    show (eYS (F u) B.R.m le_rfl s).1 = s.1
    rw [eYS_end (F u) B.R.m le_rfl (Or.inr rfl)]
    exact (hF u).1.eY _ _ (Or.inr rfl) s
  have hy1 := hyS s
  have hy2 := hyS s'
  have hemb : ∀ τ, Formalism.L2.Forms.atInf (Formalism.L2.Forms.embT (I.rec7 l Z)) (Tl.ga c).1.1 τ =
      (((I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))).1).map (embAt B.embLL B.fields.emb τ) := fun τ =>
    congrArg (fun f : B.host.E →+* ℂ => ((I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))).1.map f) (B.fields_embC τ).symm
  have e1 := TilX.frMul_inv_eq B.fields.emb B.embLL ((I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))) s s'
    (fun τ => (congrFun hy1 τ).symm.trans ((hs τ).trans (congrArg₂ (· * ·) (hemb τ) (congrFun hy2 τ))))
  have e2 := trFr_apply B.fields.emb B.embLL ((I.stp u a B.R.m).gam _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c)))
    ((I.stp u a B.R.m).chr _ ((I.stp u a B.R.m).mv (I.perIn u a).b0 ((I.perIn u a).tilPt c))) (φ ((I.perIn u a).tilC c)) s
  rw [e1, ← hka2 c] at e2
  exact e2
end GlobalTheory.Mem.Col2.TwP
