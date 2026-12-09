-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.clsP_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:46.925654+00:00
-- url     : https://prove2.me/submissions/3734c99e-b813-4320-bd9d-c66865987448

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_5b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEmbFIff
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_Mem_Col2_RowTie_mem_Fi_iff
import Theorems.hex_10.hex_13.Thm_GlobalTheory_Mem_Col2_RowTie_rat_iff
import Theorems.hex_38.hex_5a.Thm_GlobalTheory_Mem_Col2_RowTie_lat_iff
import Theorems.hex_a6.hex_6b.Thm_GlobalTheory_Mem_Col2_RowTie_petersson_apply
import Theorems.hex_63.hex_6d.Thm_GlobalTheory_Mem_Col2_RowTie_rowPar_eq
import Theorems.hex_36.hex_3e.Thm_GlobalTheory_Mem_Col2_RowTie_VV_shW
import Theorems.hex_1f.hex_fe.Thm_GlobalTheory_Mem_Col2_RowTie_delStd_shW
import Theorems.hex_c8.hex_7e.Thm_GlobalTheory_Mem_Col2_RowTie_mem_baseL_one
import Theorems.hex_64.hex_72.Thm_GlobalTheory_Mem_Col2_RowTie_sgHC_eq
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bf.hex_9d.Thm_Formalism_L2_Col_RowPar_sg_eq
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_2c.hex_a3.Thm_Formalism_L2_Col_Val_rat
import Theorems.hex_86.hex_bb.Thm_Formalism_L2_Col_ciQE_one
import Theorems.hex_6d.hex_3a.Thm_Formalism_L2_Col_plUnder_vGs
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_66.hex_29.Thm_GlobalTheory_BasePrimes_primes_ok
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_21.hex_a4.Thm_GlobalTheory_LvT_Built_ValLat_mem_closure_iff
import Theorems.hex_49.hex_17.Thm_GlobalTheory_LvT_Inh_resChar_mem_plEq
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_1a.hex_5a.Thm_GlobalTheory_Mem_Col2_Lsh_empty
import Theorems.hex_e6.hex_3e.Thm_GlobalTheory_Mem_Col2_MetricTie_ipVal_step
import Theorems.hex_86.hex_44.Thm_GlobalTheory_Mem_Col2_MetricTie_nfAll_shift
import Theorems.hex_58.hex_31.Thm_GlobalTheory_Mem_Col2_MetricTie_norm_step
import Theorems.hex_80.hex_1b.Thm_GlobalTheory_Mem_Col2_RowTie_Lsh_empty
import Theorems.hex_4c.hex_d1.Thm_GlobalTheory_Mem_Col2_RowTie_exists_cls
import Theorems.hex_1a.hex_0e.Thm_GlobalTheory_Mem_Col2_TC_spaces_in_coordinates
import Theorems.hex_90.hex_26.Thm_GlobalTheory_Mem_Col2_levOk_base
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory.Mem.Col2.RowTie
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)),
    ∀ u : B.Word, ∃ (KP : ClsPTied (D := (I.rec7 l Z)) u) (W : ValPTied u KP),
      I.ReadsP I.mu0 KP.lev.Lb KP.lev.U KP.lev.chi (fun c => (KP.y c).1) KP.lat (fun c s => (KP.stabI c s).1) ∧
      NormPTie W ∧ ∀ z c (s : FrP (I.rec7 l Z)) s', s'.1 = s.1 → W.eW z c s = z c s' := by
  intro B X I hI hP l Z u
  have hgP : gramP (I.rec7 l Z) = 1 := (spaces_in_coordinates I hI hP l Z).2.1
  have hQ : I.Q I.mu0 = ∅ := by
    show QE I.sel ((I.tup I.mu0 : Tup B.fields.F B.fields.E B.fields.K I.S) : Chr B.fields.F B.fields.E B.fields.K) = ∅
    rw [I.trueColumn_tuple_trivial_eq_one]
    exact ciQE_one I.sel
  have hbad : badG (I.rec7 l Z) = plUnder B.host.F (B.primes X).vGs := by
    ext v
    exact (plUnder_vGs B.sp.cm (BasePrimes.primes_ok B X).1 v).symm
  obtain ⟨L, R, hLb, hpt, hlev, hchr, hst, hstc⟩ := exists_cls (X := B.fields) B.sp.cm (rowTyG I.Ch I.Ps)
    (levQX B.R I.sel (I.tup I.mu0)) (fun _ => True) B.embLL hQ (levOk_base B X).split B.R.f (gramP (I.rec7 l Z)) hgP
    (badG (I.rec7 l Z)) hbad
  let KP : ClsPTied (D := I.rec7 l Z) u :=
    { lev := L
      y := R.y
      y_bij := R.y_bij
      lat := fun c => ((I.stX I.mu0).rep c).1.1.deco.1.N
      y_lat := R.y_lat
      lat_fin := fun c => (Module.Finite.iff_fg (R := 𝓞 (I.rec7 l Z).host.E)
        (M := Fin ((I.rec7 l Z).R.N (I.rec7 l Z).R.m - 1) → (I.rec7 l Z).host.E)).2 ((I.stX I.mu0).rep c).1.1.deco.2.lat.fg
      stabI := R.stabI
      stabI_inj := R.stabI_inj
      stabI_range := fun c γ => R.stabI_range c γ.1 γ.2 }

  have hemb : Formalism.L2.Forms.embT (I.rec7 l Z) = embAt B.embLL B.fields.emb := by
    funext τ
    ext y
    show B.host.φ₀ _ = _
    rw [← B.embE_φ₀]
    rfl
  have hsg : (I.perIn u I.mu0).sgT = Formalism.L2.Forms.sgT (D := I.rec7 l Z) u := by
    funext τ
    obtain ⟨a, ha⟩ := B.R.t_odd
    have e1 : B.R.m * (B.R.t + 1) / 2 = B.R.m * (a + 1) := by
      rw [ha, show B.R.m * (2 * a + 1 + 1) = 2 * (B.R.m * (a + 1)) by ring]; omega
    have e2 : (B.R.t + 1) / 2 = a + 1 := by omega
    show GlobalTheory.Mem.Col2.shW (B.wts.sgW τ) (-((B.R.m : ℤ) * (((B.R.t + 1) / 2 : ℕ) : ℤ))) =
      Formalism.L2.Forms.shW (B.wts.sgW τ) ((B.R.m * (B.R.t + 1) / 2 : ℕ) : ℤ)
    rw [e1, e2]
    unfold GlobalTheory.Mem.Col2.shW Formalism.L2.Forms.shW
    congr 1
  have hF : FOk B.fields.emb B.embLL := (base_fields_primes_ok B X).2.2.2.1
  have hS : (I.stX I.mu0).Ok := (l.per u I.mu0).step
  have hsh : shiftOf (Formalism.L2.Forms.sgT (D := I.rec7 l Z) u) = shiftOf (I.perIn u I.mu0).sgT := congrArg shiftOf hsg.symm
  have hnf : nfAll (I.perIn u I.mu0).sgT = nfAll B.wts.sgW := MetricTie.nfAll_shift _ _ _ fun _ _ => rfl
  have hG : ∀ (e : Tau B.R → B.host.E →+* ℂ) τ, gramC (gramP (I.rec7 l Z)) e τ = 1 := fun e τ => by
    rw [hgP]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  letI : Fintype (I.stX I.mu0).Cl := (I.perIn u I.mu0).clFin (l.per u I.mu0)
  let W : ValPTied (D := I.rec7 l Z) u KP :=
    { sg := fun τ i => by
        have h2 := (sgHC_eq (B.hcW u τ) i).trans (congrArg (fun P => RowPar.sgHC P i) (rowPar_eq B u τ))
        exact (RowPar.sg_eq (B.hc τ) i).trans (congrArg (· - _) h2.symm)
      eW := LinearEquiv.refl ℂ ((I.stX I.mu0).Cl → Fr B.fields.emb B.embLL (B.R.N B.R.m - 1) → ℂ)
      ptC := fun z => mem_Fi_iff (I.stX I.mu0) B.fields.emb B.embLL (I.perIn u I.mu0).sgT L hemb hsg R.y R.y_bij R.stabI
        (fun c γ => R.stabI_range c γ.1 γ.2) hst hstc z
      ipP := fun o ho z z' P Q _ _ hz hz' => by
        have h1 := petersson_apply (I.perIn u I.mu0) B.fields.emb B.embLL (l.per u I.mu0) z z'
        refine h1.trans (Finset.sum_congr rfl fun c _ => congrArg _ ?_)
        have h2 := MetricTie.ipVal_step B.fields.emb B.embLL (I.perIn u I.mu0).sgT hnf hsh (hG _) (fun y => y) (fun _ => rfl)
          o ho (P c) (Q c)
        exact (congrArg₂ (fun a b => ipVal B.fields.emb B.embLL (I.perIn u I.mu0).sgT a b) (hz c) (hz' c)).trans h2
      rat := fun z => rat_iff (I.stX I.mu0) B.fields.emb B.embLL (I.perIn u I.mu0).sgT (l.fmL u I.mu0).famP
        (VV_shW B.wts.sgW _) hsh z
      lat := fun x => lat_iff (I.stX I.mu0) B.fields.emb B.embLL (I.perIn u I.mu0).sgT (l.fmL u I.mu0).famP hS hsh hemb
        (I.rec7 l Z).plEq (I.rec7 l Z).what₂.places.resChar (I.rec7 l Z).what₂.places.resChar_prime
        (GlobalTheory.LvT.Inh.resChar_mem_plEq (I.rec7 l Z)) (fun w => IntSpan (I.rec7 l Z) w B.wts.sgW)
        (fun w Q => by
          have h := GlobalTheory.LvT.Built.ValLat.mem_closure_iff B.embLL ((I.rec7 l Z).plEq w) (intW (I.rec7 l Z).what₂.places w)
            ((I.rec7 l Z).val_nonneg_iff w) B.wts.sgW Q
          rw [← delStd_shW B.wts.sgW (-((B.R.m : ℤ) * (((B.R.t + 1) / 2 : ℕ) : ℤ)))] at h
          exact h)
        _ (fun c => RowTie.Lsh_empty _) x }
  refine ⟨KP, W, ⟨fun x => (hLb x).trans (mem_baseL_one B _ x).symm, fun _ => rfl, hpt, hlev, hchr, hst⟩, ?_, ?_⟩
  · intro s x Pc hPc o ho
    refine (MetricTie.norm_step B.fields.emb B.embLL (I.perIn u I.mu0).sgT (I.stX I.mu0) hF hS (l.fmL u I.mu0).famP hnf hsh (hG _)
      (fun y => y) (fun _ => rfl) s x Pc (fun c z => congrFun (hPc c) z) o ho).trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    rfl
  · intro z c s s' h
    exact congrArg (z c) (Subtype.ext h.symm)
end GlobalTheory.Mem.Col2.TC
