-- Prove2me | solution 1 for GlobalTheory.Dict.exists_theta_sublattice_jet_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:36:23.049134+00:00
-- url     : https://prove2.me/submissions/2bb862a9-5440-4391-92b0-963fc3dc8b07

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_FlatMemLatIffStdLat
import Definitions.hex_69.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsotropicCoefficientSplitting
import Definitions.hex_49.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTranslateJetNeZero
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_13.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBasisSpanEqOfCommensurable
import Definitions.hex_c6.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HermFormDiagonalEq
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_6a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CoeffEqZeroOfOrthonormal
import Definitions.hex_a2.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaSublatticeJetNeZero
import Theorems.hex_a4.hex_ea.Thm_GlobalTheory_Dict_SubJet_exists_jet_of_periods
import Theorems.hex_bb.hex_14.Thm_GlobalTheory_Dict_SubJet_colEquiv_apply
import Theorems.hex_f7.hex_d1.Thm_GlobalTheory_Dict_SubJet_exists_basis_cols
import Theorems.hex_f5.hex_26.Thm_GlobalTheory_Dict_SubJet_EF_mem_mul
import Theorems.hex_b9.hex_0a.Thm_GlobalTheory_Dict_SubJet_exists_EF_eq
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_Dict_SubJet_EF_quad
import Theorems.hex_13.hex_a6.Thm_GlobalTheory_Dict_SubJet_exists_basis_smul
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5b.hex_45.Thm_GlobalTheory_Dict_exists_torus_of_selfD
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_c3.hex_57.Thm_GlobalTheory_Dict_hx_ortho
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_5f.hex_ab.Thm_GlobalTheory_Jet_polyDeriv_comp_equiv
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory.Dict.SubJet
namespace GlobalTheory.Dict
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : 𝓞 E, (w : E) + cc (w : E) = 1 → ∀ L : Lt E r, SelfD X L → ∀ x ∈ X.dom, X.IsOrtho x → ∀ t : ℝ, 0 < t → (∀ τ, X.c τ = t) → ∀ (𝔐 : Ideal (𝓞 E)) (M : ℕ), Odd M → 𝔐 * conjI 𝔐 = Ideal.span {(M : 𝓞 E)} → ∀ P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n), P ≠ 0 → 3 * P.totalDegree + 2 ≤ M → ∃ F : (Fin n → Fin g → ℂ) → ℂ, Differentiable ℂ F ∧ (∀ u : Matrix (Fin n) (Fin r) E, (∀ b, u b ∈ 𝔐 • L) → ∀ z, F z = epsW X (w : E) u * cexp (-(Real.pi * ∑ b, hx X bas idx x (z b + (1 / 2 : ℂ) • pv X idx x (u b)) (pv X idx x (u b)))) * F (fun b => z b + pv X idx x (u b))) ∧ I2.polyDeriv P (letterDir X hr idx) F 0 ≠ 0 := by
  intro E _ _ _ r X g q0 hr bas idx n hs hn w hw L hL x hxd ho t ht hc 𝔐 M _ hM P hP hdeg
  have hM0 : M ≠ 0 := by omega
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM0
  obtain ⟨-, -, him, -, -, hinj, -⟩ := hx_laws E r X g bas idx n hs hn x hxd
  obtain ⟨hdiag, -⟩ := hx_ortho E r X g bas idx hs x hxd ho
  obtain ⟨T, ψ, -, -, -, hT, -⟩ := exists_torus_of_selfD E r X g bas idx hs w hw L hL x hxd ho t ht hc
  let pl : (Fin r → E) →+ (Fin g → ℂ) := AddMonoidHom.mk' (pv X idx x) fun u v => by
    simp only [pv, per_add]
    rfl
  have hpl : ∀ u, pl u = pv X idx x u := fun _ => rfl
  have hb₀ : ∀ z, z ∈ Submodule.span ℤ (Set.range (T.b.map (ψ.symm.restrictScalars ℝ))) ↔
      ∃ u ∈ L, z = pl u := by
    intro z
    have h1 : z ∈ Submodule.span ℤ (Set.range (T.b.map (ψ.symm.restrictScalars ℝ))) ↔ ψ z ∈ T.L := by
      simp only [Module.Basis.mem_span_iff_repr_mem, Module.Basis.map_repr]
      rfl
    rw [h1, hT]
    simp only [ψ.injective.eq_iff, hpl]
  obtain ⟨b₁, hb₁⟩ := exists_basis_smul pl _ hb₀ hM0 hM
  let s : ℂ := (Real.sqrt (t / M) : ℝ)
  have htM : 0 < t / M := by positivity
  have hs0 : s ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 htM).ne'
  have hss : (M : ℂ) * (s * s) = t := by
    simp only [s]
    rw [← ofReal_mul, Real.mul_self_sqrt htM.le]
    push_cast
    field_simp
  let e : Harm.Var X.Ψ q0 X.p0 (Fin n) ≃ Fin n × Fin g :=
    ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)).trans
      (Equiv.prodCongr (Equiv.refl _) ((rowOf X hr).trans idx.symm))
  let Φ := colEquiv e s hs0
  have hH : ∀ z z', (M : ℂ) * I2.Hf (Φ z) (Φ z') = ∑ b, hx X bas idx x (z b) (z' b) := by
    intro z z'
    simp only [hdiag, hc]
    rw [I2.Hf, Finset.mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [colEquiv_apply, colEquiv_apply, map_mul, conj_ofReal, ← hss]
    ring
  obtain ⟨b, hb⟩ := exists_basis_cols Φ b₁
  let p : (Fin n → (𝔐 • L : Lt E r)) →+ EuclideanSpace ℂ (Harm.Var X.Ψ q0 X.p0 (Fin n)) :=
    AddMonoidHom.mk' (fun a => Φ fun k => pl (a k)) fun a a' => by
      rw [← map_add]
      congr 1
      funext k
      exact map_add pl _ _
  have hp : ∀ a, p a = Φ fun k => pv X idx x (a k) := fun _ => rfl
  have hI : ∀ a a', (I2.Hf (p a) (p a')).im = ((∑ k, EF X (a k) (a' k) : ℚ) : ℝ) / M := by
    intro a a'
    have h := congrArg Complex.im (hH (fun k => pv X idx x (a k)) fun k => pv X idx x (a' k))
    rw [← ofReal_natCast, im_ofReal_mul, im_sum] at h
    simp only [him] at h
    rw [hp, hp, eq_div_iff hMR, mul_comm, h, Rat.cast_sum]
  have hZ : ∀ u v : Fin n → Fin r → E, (∀ k, u k ∈ 𝔐 • L) → (∀ k, v k ∈ 𝔐 • L) →
      ∃ m : ℤ, ∑ k, EF X (u k) (v k) = M * m := by
    intro u v hu hv
    choose m hm using fun k => EF_mem_mul hL hM (hu k) (hv k)
    exact ⟨∑ k, m k, by simp only [hm, Int.cast_sum, Finset.mul_sum]⟩
  obtain ⟨G, hG, hlaw, hG0⟩ := exists_jet_of_periods p
    (fun a a' h => funext fun k => Subtype.ext (hinj (congrFun (Φ.injective h) k))) b
    (fun y => by
      obtain ⟨z, rfl⟩ := Φ.surjective y
      simp only [hb, hb₁]
      constructor
      · intro h
        choose u hu hu' using h
        exact ⟨fun k => ⟨u k, hu k⟩, congrArg Φ (funext fun k => (hu' k).symm)⟩
      · rintro ⟨a, ha⟩ k
        exact ⟨a k, (a k).2, (congrFun (Φ.injective ha) k).symm⟩)
    (fun a a' => by
      obtain ⟨m, hm⟩ := hZ _ _ (fun k => (a k).2) fun k => (a' k).2
      refine ⟨m, ?_⟩
      rw [hI, hm]
      push_cast
      field_simp)
    (fun φ => by
      choose u hu hu' using fun k => exists_EF_eq hs hL hM0 hM
        (φ.comp (AddMonoidHom.single (fun _ : Fin n => (𝔐 • L : Lt E r)) k))
      refine ⟨fun k => ⟨u k, hu k⟩, fun a' => ?_⟩
      rw [hI]
      simp only [hu']
      conv_lhs => rw [← Finset.univ_sum_single a', map_sum]
      rw [← Finset.mul_sum]
      push_cast
      field_simp
      rfl)
    (fun a => ((∑ k, EF X (a k) ((w : E) • (a k : Fin r → E)) : ℚ) : ℝ) / M)
    (fun a a' => by
      obtain ⟨m, hm⟩ := hZ _ (fun k => (w : E) • (a' k : Fin r → E)) (fun k => (a k).2)
        fun k => Submodule.smul_mem _ w (a' k).2
      refine ⟨m, ?_⟩
      simp only [hI, Pi.add_apply, Submodule.coe_add, EF_quad hw, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hm]
      push_cast
      field_simp)
    M P hP hdeg hs0
  refine ⟨G ∘ Φ.toContinuousLinearEquiv, hG.comp Φ.toContinuousLinearEquiv.differentiable, fun u hu z => ?_, ?_⟩
  · have h := hlaw (fun k => ⟨u k, hu k⟩) (Φ z)
    rw [hp, ← map_add, mul_div_cancel₀ _ hMR, mul_comm (M : ℂ), _root_.mul_assoc (Real.pi : ℂ) M,
      _root_.mul_assoc (Real.pi : ℂ) M, hH, hH] at h
    simp only at h
    obtain ⟨m, hm⟩ := hZ u (fun k => (w : E) • u k) hu fun k => Submodule.smul_mem _ w (hu k)
    have hadd : ∑ k, hx X bas idx x (z k + (1 / 2 : ℂ) • pv X idx x (u k)) (pv X idx x (u k)) =
        ∑ k, hx X bas idx x (z k) (pv X idx x (u k)) +
          1 / 2 * ∑ k, hx X bas idx x (pv X idx x (u k)) (pv X idx x (u k)) := by
      simp only [hdiag, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    change G (Φ z) = _ * G (Φ (z + fun k => pv X idx x (u k)))
    rw [h, hadd, epsW, hm, ← _root_.mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine (_root_.one_mul _).symm.trans (congrArg (· * G (Φ z)) ?_)
    refine (Complex.exp_int_mul_two_pi_mul_I (M * m)).symm.trans ?_
    congr 1
    push_cast
    ring
  · rw [Jet.polyDeriv_comp_equiv, map_zero]
    convert hG0 using 2
    funext l
    ext i
    change s * (Pi.single (e l).1 (Pi.single (e l).2 1) : Fin n → Fin g → ℂ) (e i).1 (e i).2 = _
    by_cases h : i = l
    · simp [h]
    · have h' : e i ≠ e l := fun h0 => h (e.injective h0)
      by_cases h1 : (e i).1 = (e l).1
      · have h2 : (e i).2 ≠ (e l).2 := fun h2 => h' (Prod.ext h1 h2)
        simp [h, h1, h2]
      · simp [h, h1]
end GlobalTheory.Dict
