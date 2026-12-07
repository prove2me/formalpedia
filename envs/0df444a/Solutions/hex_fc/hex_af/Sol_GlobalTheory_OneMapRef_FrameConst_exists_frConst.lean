-- Prove2me | solution 1 for GlobalTheory.OneMapRef.FrameConst.exists_frConst
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:06:14.986484+00:00
-- url     : https://prove2.me/submissions/bbd5db5c-5baf-451e-a8b2-6a614bcf602f

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_e3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilVacuumFiniteSelfDualLatticeSplittingStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstOrtho
import Definitions.hex_65.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymplecticBasesMatched
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_d4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSqGaussProd
import Definitions.hex_a1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPointMovesAdelicThetaByDetCharacterStatement
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormGaloisEquivariance
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormScalarExtension
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_Dict_SameSp_castFr_mem_dom
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_52.hex_17.Thm_GlobalTheory_Dict_isTheta1_of_reads_generator
import Theorems.hex_45.hex_8e.Thm_GlobalTheory_OneMapRef_FrameConst_eq_one_of_rat
import Theorems.hex_fa.hex_5f.Thm_GlobalTheory_OneMapRef_FrameConst_frOf_injective
import Theorems.hex_bf.hex_92.Thm_GlobalTheory_OneMapRef_FrameConst_hostHalfRoot_add_conj_eq_one
import Theorems.hex_52.hex_4d.Thm_GlobalTheory_OneMapRef_FrameConst_isRelTraceOneIdempotentModTwo_hostElement
import Theorems.hex_5d.hex_27.Thm_GlobalTheory_OneMapRef_FrameConst_le_of_isAA
import Theorems.hex_f3.hex_35.Thm_GlobalTheory_OneMapRef_FrameConst_om_vac_move
import Theorems.hex_e5.hex_75.Thm_GlobalTheory_OneMapRef_FrameConst_thR_smul
import Theorems.hex_09.hex_ba.Thm_GlobalTheory_OneMapRef_VacUnit_vac_eq_unit_mul
import Theorems.hex_99.hex_99.Thm_GlobalTheory_OneMapRef_exists_const_ortho
import Theorems.hex_13.hex_24.Thm_GlobalTheory_OneMapRef_hx_renum
import Theorems.hex_f7.hex_c3.Thm_GlobalTheory_OneMapRef_oneg_frames
import Theorems.hex_32.hex_aa.Thm_GlobalTheory_OneMapRef_perFr_castFr
import Theorems.hex_8f.hex_a6.Thm_GlobalTheory_OneMapRef_renum_apply
import Theorems.hex_c3.hex_d0.Thm_GlobalTheory_OneMapRef_zR_lact
import Theorems.hex_6b.hex_66.Thm_GlobalTheory_OneMapRef_zR_renum
import Theorems.hex_d9.hex_c8.Thm_GlobalTheory_SW_Base_stdL_mem_Vset
import Theorems.hex_c5.hex_28.Thm_GlobalTheory_SW_Lev_lin_apply
import Theorems.hex_84.hex_46.Thm_GlobalTheory_SW_Lev_mem_mapL
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_b8.hex_64.Thm_GlobalTheory_SW_TensVac_vacua
import Theorems.hex_71.hex_1b.Thm_GlobalTheory_WeilVacMove_isVacO_om
import Theorems.hex_de.hex_2d.Thm_P2M_GlobalTheory_SW_Lev_lin_inv__7138958e0013
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
namespace GlobalTheory.OneMapRef
theorem anFib_move_renum : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r g g' : ℕ) (X' X : Data D.host.E r) (hX : SameSp X' X) (bas' : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] X'.Λ) (idx' : Fin g' ≃ X'.Ψ × Fin r) (e' : Fin g' ≃ Lt1 Dw) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (e : Fin g ≃ Lt1 Dw), IsSympl X' bas' → IsSympl X bas → Matched c σ X' idx' e' → Matched c σ X idx e → ∀ x ∈ X'.dom, ∀ L : Lt D.host.E r, SelfD X' L → ∀ ga : GL (Fin r) D.host.E, IsUn X ga → letI : Algebra c.F ℂ := σ.toAlgebra; ∀ (y : FrPt Xo c ℂ) (A' : AnFib X' bas' idx' e' x L y) (th' : (Fin g' → ℂ) → ℂ), A'.Reads 1 y.s th' → ∃ (A : AnFib X bas idx e (lact ga (castFr hX.psi x)) (mapL ga L) y) (th : (Fin g → ℂ) → ℂ), A.Reads 1 y.s th ∧ (∀ mk : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E), A'.Marked mk → A.Marked (mvMap ga mk)) ∧ ∀ (n : ℕ) (v' : GlobalTheory.Ker.WR X' n) (v : GlobalTheory.Ker.WR X n), (∀ (τ : X'.Ψ) (k : Fin n), v ⟨τ.1, hX.psi ▸ τ.2⟩ k = ((ga : Matrix (Fin r) (Fin r) D.host.E).map τ.1) *ᵥ v' τ k) → GlobalTheory.Ker.gaussR X bas idx (lact ga (castFr hX.psi x)) (GlobalTheory.Ker.zR X idx (lact ga (castFr hX.psi x)) v) * ∏ b, th (GlobalTheory.Ker.zR X idx (lact ga (castFr hX.psi x)) v b) = GlobalTheory.Ker.gaussR X' bas' idx' x (GlobalTheory.Ker.zR X' idx' x v') * ∏ b, th' (GlobalTheory.Ker.zR X' idx' x v' b) := by
  intro D H Dw l Xo c σ r g g' X' X h bas' idx' e' bas idx e hs' hs hm' hm x hxd L hL ga hga
  letI : Algebra c.F ℂ := σ.toAlgebra
  intro y A th' hth
  let q : Fin g' ≃ Fin g := e'.trans e.symm
  have hq (j) : e (q j) = e' j := e.apply_symm_apply _
  have hpv (v) : renum q (pv X idx (castFr h.psi x) v) = pv X' idx' x v := by
    funext j
    rw [renum_apply, hm.1, hm'.1, hq, perFr_castFr h]
  have hty (j) : rowType X (idx (q j)) = rowType X' (idx' j) := by rw [hm.2, hm'.2, hq]
  have hx1 := h.castFr_mem_dom hxd
  obtain ⟨-, -, -, -, -, -, -, hinv⟩ := hx_laws _ r X g bas idx 0 hs Even.zero _ hx1
  obtain ⟨hdom, hpv2, -, hhx2⟩ := hinv ga hga
  have hhx (z w) : hx X bas idx (lact ga (castFr h.psi x)) z w = hx X' bas' idx' x (renum q z) (renum q w) := by
    rw [hhx2, hx_renum h hs' hs hxd q hpv]
  have hp (v) : renum q (pv X idx (lact ga (castFr h.psi x)) (Lev.lin ga v)) = pv X' idx' x v :=
    (congrArg (renum q) (hpv2 v)).trans (hpv v)
  have hp' (v) : renum q (pv X idx (lact ga (castFr h.psi x)) v) = pv X' idx' x (Lev.lin ga⁻¹ v) := by
    rw [← hp, Lev.lin_inv']
  have hlat (z) : (∃ v ∈ L, renum q z = pv X' idx' x v) ↔
      ∃ v ∈ mapL ga L, z = pv X idx (lact ga (castFr h.psi x)) v :=
    ⟨fun ⟨v, hv, hz⟩ => ⟨Lev.lin ga v, ⟨v, hv, rfl⟩, (renum q).injective (hz.trans (hp v).symm)⟩,
      fun ⟨v, hv, hz⟩ => ⟨_, Lev.mem_mapL.1 hv, (congrArg (renum q) hz).trans (hp' v)⟩⟩
  refine ⟨
    { ex := fun z => A.ex (renum q z)
      ex_add := fun z w => by rw [map_add, A.ex_add]
      ex_onto := A.ex_onto.comp (renum q).surjective
      ex_ker := fun z => (A.ex_ker _).trans (hlat z)
      ex_lin := fun a z => by
        rw [← A.ex_lin]
        congr 1
        funext j
        simp only [renum_apply, hty]
      hol := fun U f => ?_
      der := fun ℓ => ⟨?_, fun U hU f => ?_⟩
      fr := fun j z => A.fr j (renum q z)
      fr_hol := fun j => (A.fr_hol j).comp (renum q).differentiableOn fun z hz => hz
      fr_ne := fun j z => A.fr_ne j _
      fr_g := fun j j' z => A.fr_g j j' _
      fr_0 := fun j => by rw [map_zero]; exact A.fr_0 j
      χ := fun v => A.χ (Lev.lin ga⁻¹ v)
      χ_norm := fun v hv => A.χ_norm _ (Lev.mem_mapL.1 hv)
      fr_per := fun v hv j z hz => by
        rw [hhx, hhx, map_add, hp']; exact A.fr_per _ (Lev.mem_mapL.1 hv) j _ hz },
    fun z => th' (renum q z), fun j z => hth j (renum q z), fun mk hk a ha => ?_, fun n v' v hv => ?_⟩
  · exact ⟨(A.hol U f).1.preimage (renum q).continuous,
      (A.hol U f).2.comp (renum q).differentiableOn fun z hz => hz⟩
  · simpa only [map_zero] using (A.der ℓ).1
  · rw [(A.der ℓ).2 U hU f]
    have h1 := (renum q).comp_right_fderiv (f := fun z => ReciprocityTheory.ChartRestriction.G.Geo.Tor.valAt' (A.ex z).left U f) (x := 0)
    have h2 : renum q (Pi.single (e.symm ℓ) 1) = Pi.single (e'.symm ℓ) 1 := by
      funext j
      rw [renum_apply]
      have h3 : q j = e.symm ℓ ↔ j = e'.symm ℓ := by
        rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply, hq]
      simp only [Pi.single_apply, h3]
    rw [← h2]
    rw [map_zero] at h1
    exact (congrArg (fun F => F (Pi.single (e.symm ℓ) 1)) h1).symm
  · rw [hk a ha, ← hp]
    change A.ex _ = A.ex _
    congr 3
    rw [Lev.lin_apply, mulVec_smul]
    rfl
  · have hv2 : v = fun τ k => ((ga : Matrix (Fin r) (Fin r) D.host.E).map τ.1) *ᵥ v' ⟨τ.1, h.psi.ge τ.2⟩ k := by
      funext τ k
      exact hv ⟨τ.1, h.psi.ge τ.2⟩ k
    have hz (k) : renum q (Ker.zR X idx (lact ga (castFr h.psi x)) v k) = Ker.zR X' idx' x v' k := by
      rw [hv2, zR_lact idx _ ga hga (fun τ => v' ⟨τ.1, h.psi.ge τ.2⟩), zR_renum h hs' hxd q hpv]
    simp only [Ker.gaussR, hhx, hz]
end GlobalTheory.OneMapRef
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
namespace GlobalTheory.OneMapRef.FrameConst
variable {D : D7} {S T : HSp D} {r : ℕ}
section Geo
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ}
theorem exists_const (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) (hr1 : 1 ≤ r) (hA : l.A = 1) (k : U.Comp)
    {t : ℝ} (ht : ∀ τ, (U.X k).c τ = t) (hsd : SelfD (U.X k) (U.X k).Λ) {n : ℕ} (hn : Even n) {g : ℕ}
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (U.X k).Λ) (idx : Fin g ≃ (U.X k).Ψ × Fin r) (e : Fin g ≃ Lt1 Dw)
    (hs : IsSympl (U.X k) bas) (hm : Matched c σ (U.X k) idx e) :
    ∃ φ : TF n g, GlobalTheory.SW.IsSB φ ∧ ∀ (x : Frame (U.X k).Ψ r) (hx : x ∈ (U.X k).dom), (U.X k).IsOrtho x →
      ∀ (g' : ℕ) (bas' : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] (U.X k).Λ) (idx' : Fin g' ≃ (U.X k).Ψ × Fin r)
        (e' : Fin g' ≃ Lt1 Dw), IsSympl (U.X k) bas' → Matched c σ (U.X k) idx' e' →
      letI : Algebra c.F ℂ := σ.toAlgebra
      ∀ (A : AnFib (U.X k) bas' idx' e' x (U.X k).Λ (ptC U k ⟨x, hx⟩)) (th : (Fin g' → ℂ) → ℂ),
        A.Reads 1 (ptC U k ⟨x, hx⟩).s th → ∀ p : GlobalTheory.Ker.WR (U.X k) n,
          GlobalTheory.Ker.gaussR (U.X k) bas' idx' x (GlobalTheory.Ker.zR (U.X k) idx' x p) * ∏ b, th (GlobalTheory.Ker.zR (U.X k) idx' x p b) =
            GlobalTheory.Ker.thR (U.X k) bas idx φ x p := by
  obtain ⟨v, hv⟩ := (TensVac.vacua _ _ _ _ bas idx n hs hn _ H.w0.isIntegral_coe (hostHalfRoot_add_conj_eq_one H) _ hsd 1 _
    (Base.stdL_mem_Vset n 1)).1
  obtain ⟨C, hC⟩ := exists_const_ortho D H Dw l Xo c σ r U hσ hU hr1 hA k t ht n hn g bas idx e hs hm v hv
  refine ⟨C • v, TensVac.sb_smul _ hv.1, fun x hx ho g' bas' idx' e' hs' hm' A th hth p => ?_⟩
  have key := anFib_move_renum D H Dw l Xo c σ r g g' (U.X k) (U.X k) ⟨rfl, rfl, rfl, rfl, rfl⟩ bas' idx' e' bas idx e
    hs' hs hm' hm x hx _ hsd 1 (fun a b => by simp) _ A th hth
  have e1 : lact (1 : GL (Fin r) D.host.E) (castFr (rfl : (U.X k).Ψ = (U.X k).Ψ) x) = x := by
    funext τ
    simp only [lact, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    rfl
  have e2 : mapL (1 : GL (Fin r) D.host.E) (U.X k).Λ = (U.X k).Λ := by
    simp [mapL]
  rw [e1, e2] at key
  obtain ⟨A₁, th₁, h1, -, h2⟩ := key
  rw [← h2 n p p fun τ j => by simp, hC ⟨x, hx⟩ ho A₁ th₁ h1, thR_smul, GlobalTheory.Ker.thR]
  ring
end Geo
end GlobalTheory.OneMapRef.FrameConst
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.FrameConst
variable {D : D7} {S T : HSp D} {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ}
theorem solution {hr : T.rank = r} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
    (sS : S.SigOK) (sT : T.SigOK) {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) (hη : ∃ η, IsEtaTilde D η)
    (hun : ∀ v ε, NonSplitAt D v ε → UnramAt ε χS ∧ UnramAt ε χT) {q : ℕ} {Z₀ : Fam T} (hZ : IsONeg T q Z₀)
    {ΛT : Lt D.host.E T.rank} (dS : IsSelfDualC S (stdL D.host.E S.rank)) (dT : IsSelfDualC T ΛT)
    {f₀ : WO S T → ℂ} (hf : IsVacO ψ θ S T (fun _ => 1) (cartZ T q Z₀) (stdL D.host.E S.rank : Set _) (ΛT : Set _) f₀)
    {mu : GA D T → ℂ} (hmu : MuVal T χS mu) (hQ : ∀ γ ∈ GQ T, ∀ h, mu (γ * h) = mu h)
    (hlat : ∀ h : GA D T, ∃ LT : Lt D.host.E T.rank, GlobalTheory.Ker.IsAA (latG T h) LT ∧
      GlobalTheory.Ker.IsMov (GlobalTheory.Ker.fmt T h) ΛT LT ∧ ∀ u : WO S T,
        u ∈ (latO S T (stdL D.host.E S.rank : Set _) (LT : Set _) fun _ => True) ↔
          ∃ u₀ ∈ (latO S T (stdL D.host.E S.rank : Set _) (ΛT : Set _) fun _ => True), u = actO S T 1 h u₀)
    (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) (hr1 : 1 ≤ r) (hA : l.A = 1) {t : ℝ}
    (ht : ∀ k τ, (U.X k).c τ = t) (dict : GA D T → Σ k, Frame (U.X k).Ψ r)
    (hpt : ∀ h, IsPt ψ θ S hr U q Z₀ (dict h).1 (dict h).2 h) :
    ∃ cc : U.Comp → ℂ, CUnit cc ∧ FrConst ψ θ S hr om f₀ U dict mu Z₀ cc := by
  letI : Algebra c.F ℂ := σ.toAlgebra
  have key : ∀ k : U.Comp, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ (x : Frame (U.X k).Ψ r) (h : GA D T), IsPt ψ θ S hr U q Z₀ k x h →
      ∀ γ ∈ GQ T, ∀ (g : ℕ) (eT : D.what₂.Tau ≃ (U.X k).Ψ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] (U.X k).Λ)
        (idx : Fin g ≃ (U.X k).Ψ × Fin r) (e : Fin g ≃ Lt1 Dw), IsSet ψ θ S T hr (U.X k) eT bas →
        Matched c σ (U.X k) idx e → x = frOf hr eT (mvZ θ (γ * h) Z₀) → ∀ (hx : x ∈ (U.X k).dom)
        (A : AnFib (U.X k) bas idx e x (U.X k).Λ (ptC U k ⟨x, hx⟩)) (th : (Fin g → ℂ) → ℂ),
        A.Reads 1 (ptC U k ⟨x, hx⟩).s th → ∀ w : WO S T, Ker.IsRealPt w →
          om (1, γ * h) f₀ w = a * mu h *
            (Ker.gaussR (U.X k) bas idx x (Ker.zR (U.X k) idx x (rePt θ hr eT w)) *
              ∏ b, th (Ker.zR (U.X k) idx x (rePt θ hr eT w) b)) := by
    intro k
    by_cases hk : ∃ x h, IsPt ψ θ S hr U q Z₀ k x h
    swap
    · exact ⟨1, norm_one, fun x h hp => absurd ⟨x, h, hp⟩ hk⟩
    obtain ⟨x₀, h₀, γ₀, hγ₀, g₀, eT, bas₀, idx₀, e₀, hx₀, hS, hm₀, rfl, hsd, hL₀, rfl, A₀, th₀, hr₀, hmean⟩ := hk
    obtain ⟨-, -, -, -, hF⟩ := oneg_frames D S T r g₀ hr ψ θ _ eT bas₀ idx₀ hS Z₀ hZ
    have hortho := fun h => (oneg_frames D S T r g₀ hr ψ θ _ eT bas₀ idx₀ hS _ (hF h).1).2.2.1
    have hs₀ := hS.2.2.2.2.2.2.2
    obtain ⟨L₀, a₀, m₀, l₀⟩ := hlat (γ₀ * h₀)
    have hv := GlobalTheory.WeilVacMove.isVacO_om D ψ θ S T χS χT om hW hS.2.1 (fun _ => 1) (fun _ => 1) _ _ _ _ _ _ 1 (γ₀ * h₀)
      (fun τ => by rw [Matrix.one_mul, Matrix.mul_one]) (hF _).2.1 l₀ f₀ hf
    obtain ⟨a, ha, hval⟩ := VacUnit.vac_eq_unit_mul D S T r g₀ hr ψ θ _ eT bas₀ idx₀ hS _ H.w0.isIntegral_coe (hostHalfRoot_add_conj_eq_one H)
      (isRelTraceOneIdempotentModTwo_hostElement H) _ (hF (γ₀ * h₀)).1 L₀ _ hsd (hL₀ ▸ a₀) _ hv th₀
      (isTheta1_of_reads_generator _ H Dw l Xo c r g₀ _ bas₀ idx₀ e₀ _ _ _ A₀ hs₀ hx₀ hsd th₀ hr₀) hmean
    obtain ⟨φ, hφ, hall⟩ := exists_const U hσ hU hr1 hA k (ht k) hsd hS.2.2.2.1 bas₀ idx₀ e₀ hs₀ hm₀
    have hz : Zak ψ θ hr eT bas₀ idx₀ (frOf hr eT (mvZ θ (γ₀ * h₀) Z₀)) (a • φ) (om (1, γ₀ * h₀) f₀) :=
      ⟨hv.2.theta, fun w hw => by
        rw [hval w hw, thR_smul, hall _ hx₀ (hortho _) g₀ bas₀ idx₀ e₀ hs₀ hm₀ A₀ th₀ hr₀]⟩
    refine ⟨a / mu h₀, by rw [norm_div, ha, hmu.norm, div_one], ?_⟩
    rintro x h ⟨γ₁, hγ₁, g₁, eT₁, bas₁, -, -, -, hS₁, -, -, -, hL₁, hx₁, -⟩ γ hγ g eT₂ bas idx e hS₂ hm hx₂ hx A th hth w hw
    have he : ∀ {g' : ℕ} {eT' : D.what₂.Tau ≃ (U.X k).Ψ} {bas' : (Fin g' ⊕ Fin g' → ℤ) ≃ₗ[ℤ] (U.X k).Λ},
        IsSet ψ θ S T hr (U.X k) eT' bas' → eT = eT' := fun h' =>
      Equiv.ext fun ρ => Subtype.ext ((hS.2.2.2.2.2.2.1 ρ).trans (h'.2.2.2.2.2.2.1 ρ).symm)
    obtain rfl := he hS₁
    obtain rfl := he hS₂
    have e1 := frOf_injective hr eT (hx₁.symm.trans hx₂)
    have hfin : (γ * h)⁻¹ * (γ₁ * h) ∈ GfC T := by
      apply (hF _).2.2.2.2.1
      rw [(hF (γ₁ * h)).2.2.1, e1, ← (hF _).2.2.1, inv_mul_cancel]
      exact (hF 1).2.2.2.1 (one_mem _)
    have e2 : γ⁻¹ * γ₁ = 1 := by
      refine eq_one_of_rat hS.2.1 (mul_mem (inv_mem hγ) hγ₁) ?_
      have := (MonoidHom.normal_ker (infHom T)).conj_mem _ hfin h
      rwa [show h * ((γ * h)⁻¹ * (γ₁ * h)) * h⁻¹ = γ⁻¹ * γ₁ by group] at this
    obtain rfl : γ = γ₁ := inv_mul_eq_one.1 e2
    obtain ⟨L₁, a₁, m₁, -⟩ := hlat (γ * h)
    rw [← hL₁] at a₁
    rw [← hL₀] at a₀
    obtain rfl : L₀ = L₁ := le_antisymm (le_of_isAA a₀ a₁) (le_of_isAA a₁ a₀)
    subst hx₂
    rw [om_vac_move idx₀ hS sS sT hW hη hun hZ dS dT hf hmu m₀ m₁ (TensVac.sb_smul a hφ) hz w hw, thR_smul,
      hall _ hx (hortho _) g bas idx e hS₂.2.2.2.2.2.2.2 hm A th hth, hQ _ hγ, hQ _ hγ₀]
    ring
  choose cc hcc hkey using key
  exact ⟨cc, hcc, fun h γ hγ => hkey _ _ h (hpt h) γ hγ⟩
