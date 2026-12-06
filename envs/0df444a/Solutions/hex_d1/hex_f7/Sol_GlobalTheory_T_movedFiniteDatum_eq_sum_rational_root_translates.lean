-- Prove2me | solution 1 for GlobalTheory.T.movedFiniteDatum_eq_sum_rational_root_translates
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:21:57.09525+00:00
-- url     : https://prove2.me/submissions/158903b8-eafe-4e8b-8323-5349d8bc39d5

import Mathlib
import Definitions.hex_09.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedFiniteDatumEqSumRationalRootTranslates
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedFiniteDatumEqSumRationalRootTranslatesStatement
import Theorems.hex_ea.hex_f7.Thm_GlobalTheory_AdTh_LatOf_eq_of_parts
import Theorems.hex_48.hex_21.Thm_GlobalTheory_AdTh_MovedDatum_actO_smul
import Theorems.hex_0e.hex_85.Thm_GlobalTheory_AdTh_MovedDatum_actO_two
import Theorems.hex_0f.hex_04.Thm_GlobalTheory_AdTh_MovedDatum_core
import Theorems.hex_cb.hex_8e.Thm_GlobalTheory_AdTh_MovedDatum_exists_unit_conj
import Theorems.hex_8b.hex_76.Thm_GlobalTheory_AdTh_MovedDatum_finPart_moved
import Theorems.hex_19.hex_c9.Thm_GlobalTheory_AdTh_MovedDatum_finVec_mem
import Theorems.hex_c1.hex_b3.Thm_GlobalTheory_AdTh_MovedDatum_idem_div_mem
import Theorems.hex_f6.hex_d6.Thm_GlobalTheory_AdTh_MovedDatum_incA_nat
import Theorems.hex_43.hex_bc.Thm_GlobalTheory_AdTh_MovedDatum_infPart_finTens
import Theorems.hex_5e.hex_22.Thm_GlobalTheory_AdTh_MovedDatum_infPart_moved
import Theorems.hex_15.hex_f7.Thm_GlobalTheory_AdTh_MovedDatum_mulVec_finVec_mem
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_AdTh_MovedDatum_natCast_mem_Mb
import Theorems.hex_d7.hex_70.Thm_GlobalTheory_AdTh_MovedDatum_nsmul_mem_latO
import Theorems.hex_1c.hex_00.Thm_GlobalTheory_AdTh_MovedDatum_nsmul_std
import Theorems.hex_5b.hex_ab.Thm_GlobalTheory_AdTh_MovedDatum_smul_finTens
import Theorems.hex_eb.hex_20.Thm_GlobalTheory_AdTh_MovedDatum_smul_moved
import Theorems.hex_4d.hex_c0.Thm_GlobalTheory_AdTh_MovedDatum_smul_mt_inv
import Theorems.hex_ee.hex_5d.Thm_GlobalTheory_AdTh_MovedDatum_sub_sep_mem
import Theorems.hex_d8.hex_06.Thm_GlobalTheory_AdTh_RecPairCore_isPair_record_core
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_83.hex_a6.Thm_GlobalTheory_DatumFourierCore_thetaVector_eq_sum_heisenberg_core
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_MovedIdem_finPart_cA
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_MovedIdem_sigR_mem_intAE
import Theorems.hex_9e.hex_94.Thm_GlobalTheory_MovedLat_moved_lattices
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_PlaceDatum_infPart_idemSum
import Theorems.hex_95.hex_41.Thm_GlobalTheory_PlaceModel_heisL_heisL
import Theorems.hex_42.hex_02.Thm_GlobalTheory_T_finite_adelic_matrix_mem_lattice_of_columns
import Theorems.hex_1c.hex_2c.Thm_GlobalTheory_T_idempotentSum_conjSum_orthogonal_dvd
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_T_levelPoint_smul_integral_of_fourierCoeff_ne_zero
import Theorems.hex_be.hex_53.Thm_GlobalTheory_T_one_sub_idempotent_smul_mem_lattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Collected
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
end Collected
end Formalism.IndefR.FWT
end
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.AdTh.MovedDatum
variable {D : D7}
theorem step (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (V W : HSp D) (hV : V.gram = 1) {r : ℕ}
    (hr : W.rank = r) (ΛV : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
    (ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)) (a1 : (ΛV : Set (Fin V.rank → D.host.E)) = L0c D V)
    (a2 : (ΛW : Set (Fin W.rank → D.host.E)) = L0c D W) (a3 : IsSelfDualC V ΛV) (a4 : IsSelfDualC W ΛW)
    (a5 : (ΛV : Set (Fin V.rank → D.host.E)) = (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E)))
    {H : Geo.Tor.Host D.host.E} {Dw : Datum H} (l : Geo.Tor.Level H)
    (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E)) (hι : LatEmb W ι) (δ : ℤ)
    (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D) (he : IsIdemSum e P)
    (hP : ∀ PP ∈ P, l.Mb ≤ PP.asIdeal ∧ (2 : 𝓞 D.host.E) ∉ PP.asIdeal) (bad N : ℕ) (h : GA D V) (k : GA D W)
    (Λ : GenLat D.host.E V.rank) (mk : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E))
    (hbad : ∀ PP ∈ P, ((bad : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) (hh : SplitOffBad V bad h)
    (hΛ : ∀ v, v ∈ Λ.La ↔ (fun j => star (v j)) ∈ Bridge.hLat V (fin V h)) (hT : Λ.TrivAt l.M) (hL : Λ.LevOK N l.M)
    (hmk : MarkAd l W hr ι k mk) (Y : (Fin V.rank → LevQ Dw l) → Matrix (Fin V.rank) (Fin r) D.host.E)
    (hY : IsRoots l (latR hr (latG W k)) mk N Y) (q : Fin V.rank → LevQ Dw l)
    (hq : ∀ s : 𝓞 D.host.E, (∀ PP ∈ P, s ∈ PP.asIdeal) → ∀ b, ∃ z : Dw.La, s • (cSep l • levRep (q b)) = l.M • z)
    (γ : Matrix (Fin W.rank) (Fin V.rank) D.host.E) (u : WO V W) (hγ : colsR hr γ = δ • Y q) (hu : IsFinOf V W γ u) :
    ∃ c₀ ∈ latO V W (ΛV : Set (Fin V.rank → D.host.E)) (ΛW : Set (Fin W.rank → D.host.E)) fun _ => True,
      u = actO V W h k (Matrix.of fun a b => e * incA D ((δ : D.host.E) * ι (cSep l • levRep (q b)) a / (l.M : D.host.E))) +
        2 • actO V W h k c₀ ∧
      ψ (symplOH V W (actO V W h k
        (Matrix.of fun a b => e * incA D ((δ : D.host.E) * ι (cSep l • levRep (q b)) a / (l.M : D.host.E))))
        (2 • actO V W h k c₀)) = 1 := by
  subst hr
  have hR : ∀ v, v ∈ latR rfl (latG W k) → v ∈ latG W k := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  obtain ⟨m1, m2, m3, -, -, -⟩ := GlobalTheory.MovedLat.moved_lattices D V W ΛV ΛW a1 a2 a3 a4 h k
  obtain ⟨-, -, m4, -, m5, -⟩ := GlobalTheory.MovedLat.moved_lattices D V W ΛV ΛW a1 a2 a3 a4 1 k
  rw [show fin V 1 = 1 from map_one _, m5, a5] at m4
  obtain ⟨-, e', P', he', hP', hs'⟩ := hh
  have horth := GlobalTheory.T.idempotentSum_conjSum_orthogonal_dvd D e e' P P' bad he he' hbad hP'
  have hee := GlobalTheory.PlaceDatum.idemSum_mul_self he
  have hec := he.2
  have hcc : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, hee]
  have f1 := smul_mt_inv V h e' e hs' (by linear_combination e * horth - (e' + cA D e') * (hee + hec))
  have f2 := smul_mt_inv V h e' (cA D e) hs' (by linear_combination cA D e * horth - (e' + cA D e') * (hcc + hec))
  have i1 : finPart D e ∈ intAE D := by
    have := idem_div_mem he 1 fun PP _ => PP.isPrime.one_notMem
    rwa [show ((1 : 𝓞 D.host.E) : D.host.E) = 1 from rfl, inv_one, RingHom.map_one, mul_one] at this
  have i2 : finPart D (cA D e) ∈ intAE D := by
    rw [GlobalTheory.MovedIdem.finPart_cA]; exact GlobalTheory.MovedIdem.sigR_mem_intAE i1
  have hmove : ∀ f : AE D, finPart D f ∈ intAE D →
      f • Formalism.L2.Theta.mt V h⁻¹ = f • (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) →
      ∀ x ∈ latO V W (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E))
        (Bridge.hLat W (fin W k) : Set (Fin W.rank → D.host.E)) fun _ => True,
      f • x ∈ latO V W (Bridge.hLat V (fin V h) : Set (Fin V.rank → D.host.E))
        (Bridge.hLat W (fin W k) : Set (Fin W.rank → D.host.E)) fun _ => True := by
    intro f hf hf' x hx
    obtain ⟨x₀, hx₀, rfl⟩ := (m4 x).1 hx
    refine (m3 _).2 ⟨f • x₀, ?_, ?_⟩
    · rw [a5]; exact GlobalTheory.LatticeStable.smul_mem_latO D V W _ _ _ f hf _ hx₀
    · rw [actO_smul V W h k f hf', actO, inv_one, GlobalTheory.AdelicLatMove.mt_one, Matrix.mul_one]
  obtain ⟨k₀, hk₀, -, hk₁⟩ := hT
  obtain ⟨-, hMN, hN⟩ := hL
  have hM0 : (l.M : D.host.E) ≠ 0 := by
    have : l.M ≠ 0 := by have := l.three_le; omega
    exact_mod_cast this
  set ρ : Matrix (Fin W.rank) (Fin V.rank) D.host.E :=
    Matrix.of fun a b => (δ : D.host.E) * ι (cSep l • levRep (q b)) a / (l.M : D.host.E) with hρ
  have hy : (Matrix.of fun a b => e * incA D ((δ : D.host.E) * ι (cSep l • levRep (q b)) a / (l.M : D.host.E)) : WO V W) =
      e • GlobalTheory.LatVac.finTens 1 ρ := by
    refine GlobalTheory.AdTh.LatOf.eq_of_parts ?_ ?_ <;> ext a b
    · change infPart D (e * _) = infPart D (e * _)
      rw [RingHom.map_mul, RingHom.map_mul, GlobalTheory.PlaceDatum.infPart_idemSum he, zero_mul, zero_mul]
    · change finPart D (e * _) = finPart D (e * _)
      rw [RingHom.map_mul, RingHom.map_mul]; rfl
  have hu' : u = GlobalTheory.LatVac.finTens 1 γ :=
    GlobalTheory.AdTh.LatOf.eq_of_parts (hu.1.trans (infPart_finTens γ).symm) hu.2
  have hγ' : ∀ a b, γ a b = (δ : D.host.E) * Y q b a := fun a b => by
    have := congrFun (congrFun hγ b) a
    rw [Matrix.smul_apply, zsmul_eq_mul] at this
    exact this
  have hιm : ∀ z, (finHom W k).1 *ᵥ finVec W (ι z) ∈ latGHat W k := fun z => by
    have := mulVec_finVec_mem W k 1 (ι z) (hι.2 ▸ LinearMap.mem_range_self ι z)
    rwa [mul_one] at this
  have hX : ∀ s : 𝓞 D.host.E, (∀ b, ∃ z : Dw.La, s • (cSep l • levRep (q b)) = l.M • z) →
      incA D (s : D.host.E) • (Formalism.L2.Theta.mt W k * GlobalTheory.LatVac.finTens (D := D) 1 ρ) ∈
        latO V W (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E))
          (Bridge.hLat W (fin W k) : Set (Fin W.rank → D.host.E)) fun _ => True := by
    intro s hs
    rw [smul_moved]
    refine GlobalTheory.T.finite_adelic_matrix_mem_lattice_of_columns D V W hV k _ (infPart_moved V W k _) fun b => ?_
    obtain ⟨z, hz⟩ := hs b
    rw [finPart_moved]
    convert hιm (δ • z) using 3
    funext a
    have := congrFun (congrArg ι hz) a
    rw [map_smul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul] at this
    have t2 : (s : D.host.E) * ι (cSep l • levRep (q b)) a = l.M * ι z a := this
    rw [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Matrix.smul_apply, smul_eq_mul, hρ, Matrix.of_apply]
    field_simp
    linear_combination (δ : D.host.E) * t2
  choose j hj using fun b => (hY q b).2
  have hU : ∀ s ∈ l.Mb ^ (∑ b, j b + 1), ∃ w ∈ latO V W (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E))
      (Bridge.hLat W (fin W k) : Set (Fin W.rank → D.host.E)) fun _ => True, incA D (s : D.host.E) • u = (2 * N) • w := by
    intro s hs
    choose v hv hv' using fun b => hj b s (Ideal.pow_le_pow_right
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans (Nat.le_succ _)) hs)
    refine ⟨GlobalTheory.LatVac.finTens 1 (Matrix.of fun a b => (δ • v b) a),
      GlobalTheory.T.finite_adelic_matrix_mem_lattice_of_columns D V W hV k _ (infPart_finTens _) fun b =>
        finVec_mem W k _ (Submodule.smul_of_tower_mem _ δ (hR _ (hv b))), ?_⟩
    rw [hu', smul_finTens, ← incA_nat, smul_finTens]
    congr 1
    refine Matrix.ext fun a b => ?_
    have := congrFun (hv' b) a
    rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul] at this
    have t2 : (s : D.host.E) * Y q b a = ((2 * N : ℕ) : D.host.E) * v b a := this
    change (s : D.host.E) * γ a b = ((2 * N : ℕ) : D.host.E) * (δ • v b a)
    rw [hγ', zsmul_eq_mul, mul_left_comm, t2, mul_left_comm]
  have h1 : u - Formalism.L2.Theta.mt W k * GlobalTheory.LatVac.finTens (D := D) 1 ρ ∈
      latO V W (Formalism.L2.Pj.stdLat D.host.E V.rank : Set (Fin V.rank → D.host.E))
        (Bridge.hLat W (fin W k) : Set (Fin W.rank → D.host.E)) fun _ => True := by
    refine GlobalTheory.T.finite_adelic_matrix_mem_lattice_of_columns D V W hV k _ ?_ fun b => ?_
    · rw [Matrix.map_sub _ (RingHom.map_sub _), hu.1, infPart_moved, sub_zero]
    obtain ⟨a, ha, haq, hYa⟩ := (hY q b).1
    obtain ⟨z, hz⟩ := sub_sep_mem l (q b) a ha haq
    obtain ⟨w, hw, hw'⟩ := hmk a ha
    have hm := zsmul_mem (add_mem (add_mem (finVec_mem W k _ (hR _ hYa)) hw) (hιm z)) δ
    let fv : (Fin W.rank → D.host.E) →+ (Fin W.rank → Af D.host.F ⊗[D.host.F] D.host.E) :=
      AddMonoidHom.mk' (finVec W) fun x y => funext fun i => TensorProduct.tmul_add _ _ _
    have hfv : ∀ x, finVec W x = fv x := fun _ => rfl
    have e1 : (fun a => finPart D ((u - Formalism.L2.Theta.mt W k * GlobalTheory.LatVac.finTens (D := D) 1 ρ) a b)) =
        fv (fun a => γ a b) - (finHom W k).1 *ᵥ fv (fun a => ρ a b) := by
      rw [← hfv, ← hfv, ← finPart_moved, hu']
      funext a
      rw [Matrix.sub_apply, RingHom.map_sub]
      rfl
    rw [e1]
    convert hm using 1
    have hMu : IsUnit ((l.M : ℕ) : Af D.host.F ⊗[D.host.F] D.host.E) := by
      rw [← map_natCast (Algebra.TensorProduct.includeRight (R := D.host.F) (A := Af D.host.F) (B := D.host.E))]
      exact (IsUnit.mk0 _ hM0).map _
    apply hMu.smul_left_cancel.1
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    have g1 : l.M • (fun a => γ a b) = δ • l.M • Y q b := by
      funext a
      change l.M • γ a b = δ • l.M • Y q b a
      rw [hγ', smul_comm δ, zsmul_eq_mul]
    have g2 : l.M • (fun a => ρ a b) = δ • (ι a - l.M • ι z) := by
      rw [← map_nsmul, ← map_sub, ← hz, sub_sub_cancel]
      funext a
      simp only [Pi.smul_apply, hρ, Matrix.of_apply, nsmul_eq_mul, zsmul_eq_mul]
      field_simp
    have g3 : l.M • (Y q b - (l.M : D.host.E)⁻¹ • mk a) = l.M • Y q b - mk a := by
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul D.host.E _ (_ • _), smul_smul, mul_inv_cancel₀ hM0, one_smul]
    have hw2 : l.M • w = fv (mk a) - (finHom W k).1 *ᵥ fv (ι a) := hw'.symm
    rw [smul_comm l.M δ, smul_add l.M, smul_add l.M, hw2, hfv, hfv, ← map_nsmul fv, g3, smul_sub, ← map_nsmul fv, g1,
      ← Matrix.mulVec_smul, ← map_nsmul fv, g2]
    simp only [map_zsmul, map_sub, map_nsmul, Matrix.mulVec_smul, Matrix.mulVec_sub]
    rw [← smul_sub δ]
    congr 1
    abel
  obtain ⟨w, hw, hw'⟩ := hU _ (Ideal.pow_mem_pow (natCast_mem_Mb l) _)
  obtain ⟨s, hs, hs0, hsi⟩ := exists_unit_conj l he (fun PP hPP => (hP PP hPP).1) (∑ b, j b)
  obtain ⟨w₂, hw₂, hw₂'⟩ := hU s hs
  have hMX := hX l.M fun b => ⟨_, Nat.cast_smul_eq_nsmul _ _ _⟩
  rw [show ((l.M : 𝓞 D.host.E) : D.host.E) = l.M from map_natCast (algebraMap _ _) _, incA_nat] at hMX
  rw [← Nat.cast_pow, show ∀ n : ℕ, ((n : 𝓞 D.host.E) : D.host.E) = n from map_natCast (algebraMap _ _), incA_nat] at hw'
  obtain ⟨c, hc, hc1, hc2⟩ := core ψ V W _ _ (GlobalTheory.LatticeStable.smul_mem_latO D V W _ _ _)
    (fun x hx y hy => GlobalTheory.LatVac.char_sympl_eq_one hψ m1 m2 hx hy) e hee hec (hmove e i1 f1) (hmove _ i2 f2) N k₀ l.M
    (nsmul_mem_latO V W _ _ _ N (nsmul_std Λ.La _ hΛ N (hN.trans inf_le_left)))
    (nsmul_mem_latO V W _ _ _ k₀ (nsmul_std Λ.La _ hΛ k₀ hk₁)) hk₀ l.odd hMN
    (idem_div_mem he 2 fun PP hPP => (hP PP hPP).2) u _ h1
    (GlobalTheory.T.one_sub_idempotent_smul_mem_lattice D V W _ _ e P he _ fun s hs => hX s (hq s hs)) hMX _ w hw hw' s hs0 hsi w₂ hw₂ hw₂'
  obtain ⟨c₀, hc₀, rfl⟩ := (m3 c).1 hc
  rw [hy, actO_smul V W h k e f1]
  exact ⟨c₀, hc₀, hc1, hc2⟩
end GlobalTheory.AdTh.MovedDatum
end
section
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.AdTh.MovedDatumCore
open GlobalTheory.AdTh.MovedDatum
theorem moved_datum_core : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ (i : Fin D.R.m), VStd D i → ∀ (H : Geo.Tor.Host D.host.E) (Dw : Datum H) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)), LatEmb (Wc D i) ι → LatIsom (Wc D i) Dw.EF ι → ∃ δ : ℤˣ, ∀ (t : T0) (l₂ : Geo.Tor.Level H) (φ : (Fin (Vc D i).rank → LevQc Dw l₂) → ℂ), PhiIs R i (RingHom.id ℂ) t ι (Mfr l₂ • ⊤) φ → (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → l₂.Mb ≤ PP.asIdeal ∧ ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ (bad N : ℕ) (h : GA D (Vc D i)) (k : GA D (Wc D i)) (Λ : GenLat D.host.E (Vc D i).rank) (mk : Dw.La →ₗ[𝓞 D.host.E] (Fin D.R.r → D.host.E)), (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ((bad : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → SplitOffBad (Vc D i) bad h → (∀ v, v ∈ Λ.La ↔ (fun j => star (v j)) ∈ Bridge.hLat (Vc D i) (fin (Vc D i) h)) → Λ.TrivAt l₂.M → Λ.LevOK N l₂.M → MarkAd l₂ (Wc D i) (rank_Wc i) ι k mk → ∀ (Y : (Fin (Vc D i).rank → LevQ Dw l₂) → Matrix (Fin (Vc D i).rank) (Fin D.R.r) D.host.E) (γ : (Fin (Vc D i).rank → LevQ Dw l₂) → Matrix (Fin (Wc D i).rank) (Fin (Vc D i).rank) D.host.E) (u : (Fin (Vc D i).rank → LevQ Dw l₂) → WO (Vc D i) (Wc D i)), IsRoots l₂ (latR (rank_Wc i) (latG (Wc D i) k)) mk N Y → (∀ q, colsR (rank_Wc i) (γ q) = (δ : ℤ) • Y q ∧ IsFinOf (Vc D i) (Wc D i) (γ q) (u q)) → R.ωP i t (h, k) (R.vP i t) = ((Nat.card (Fin (Vc D i).rank → LevQ Dw l₂) : ℂ))⁻¹ • ∑ᶠ q : Fin (Vc D i).rank → LevQ Dw l₂, hatC l₂ φ q • heisO R.ψ (Vc D i) (Wc D i) (u q) (R.ωP i t (h, k) (R.vacP i)) := by
  intro D G _ _ Pl0 T0 A Ks _ _ _ R F hR i hV H Dw ι hι hiso
  obtain ⟨δ, hδ⟩ := GlobalTheory.DatumFourierCore.thetaVector_eq_sum_heisenberg_core D G Pl0 T0 A Ks R F hR i hV H Dw ι hι hiso
  refine ⟨δ, fun t l φ hφ hP bad N h k Λ mk hbad hh hΛ hT hL hmk Y γ u hY hu => ?_⟩
  obtain ⟨e, he, -⟩ := id hφ
  obtain ⟨hp, -, a1, a2, a3, a4, a5⟩ := GlobalTheory.AdTh.RecPairCore.isPair_record_core D G Pl0 T0 A Ks R F hR i t hV
  obtain ⟨hψ, hvac⟩ := (hR.thP.vP i t).1
  rw [hδ t l φ hφ hP e he, map_smul]
  by_cases hfin : Finite (Fin (Vc D i).rank → LevQ Dw l)
  swap
  · haveI := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, _root_.inv_zero, zero_smul, zero_smul]
  rw [map_finsum _ (Set.toFinite _)]
  congr 1
  refine finsum_congr fun q => ?_
  rw [map_smul]
  by_cases hq : hatC l φ q = 0
  · rw [hq, zero_smul, zero_smul]
  obtain ⟨c, hc, h1, h2⟩ := step R.ψ hψ (Vc D i) (Wc D i) hp.std (rank_Wc i) (R.ΛV i) (R.ΛW i) a1 a2 a3 a4 a5 l ι hι δ
    _ e he (fun PP hPP => ⟨(hP PP (Finset.mem_union.1 hPP)).1, fun h2 => (hP PP (Finset.mem_union.1 hPP)).2 (by
      obtain ⟨c, hc⟩ : 2 ∣ D.host.QS := (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans D.host.tower_dvd
      rw [hc, mul_assoc, mul_assoc, Nat.cast_mul, Nat.cast_ofNat]; exact Ideal.mul_mem_right _ _ h2)⟩)
    bad N h k Λ mk (fun PP hPP => hbad PP (Finset.mem_union.1 hPP)) hh hΛ hT hL hmk Y hY q
    (fun s hs => GlobalTheory.T.levelPoint_smul_integral_of_fourierCoeff_ne_zero D G Pl0 T0 A Ks R i H Dw ι t l φ hφ q hq s fun PP hPP => hs PP (Finset.mem_union.2 hPP))
    (γ q) (u q) (hu q).1 (hu q).2
  have h3 : heisO R.ψ (Vc D i) (Wc D i) (2 • actO (Vc D i) (Wc D i) h k c) (R.ωP i t (h, k) (R.vacP i)) =
      R.ωP i t (h, k) (R.vacP i) := by
    rw [← actO_two, ← hp.weil.om_heis h k _ _ hvac.theta, hvac.lat.1 c hc]
  have h4 := GlobalTheory.PlaceModel.heisL_heisL (Vc D i) (Wc D i) R.ψ _ _ (R.ωP i t (h, k) (R.vacP i)) |>.trans
    (congrArg (· • _) h2)
  rw [one_smul, ← h1] at h4
  rw [hp.weil.om_heis h k _ _ hvac.theta]
  congr 1
  refine Eq.trans ?_ h4
  exact congrArg _ h3.symm
end GlobalTheory.AdTh.MovedDatumCore
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T0 : Type) (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Hk3.Core R F → ∀ (i : Fin D.R.m), VStd D i → ∀ (H : Geo.Tor.Host D.host.E) (Dw : Datum H) (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)), LatEmb (Wc D i) ι → LatIsom (Wc D i) Dw.EF ι → ∃ δ : ℤˣ, ∀ (t : T0) (l₂ : Geo.Tor.Level H) (φ : (Fin (Vc D i).rank → LevQc Dw l₂) → ℂ), PhiIs R i (RingHom.id ℂ) t ι (Mfr l₂ • ⊤) φ → (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → l₂.Mb ≤ PP.asIdeal ∧ ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) → ∀ (bad N : ℕ) (h : GA D (Vc D i)) (k : GA D (Wc D i)) (Λ : GenLat D.host.E (Vc D i).rank) (mk : Dw.La →ₗ[𝓞 D.host.E] (Fin D.R.r → D.host.E)), (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ((bad : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal) → SplitOffBad (Vc D i) bad h → (∀ v, v ∈ Λ.La ↔ (fun j => star (v j)) ∈ Bridge.hLat (Vc D i) (fin (Vc D i) h)) → Λ.TrivAt l₂.M → Λ.LevOK N l₂.M → MarkAd l₂ (Wc D i) (rank_Wc i) ι k mk → ∀ (Y : (Fin (Vc D i).rank → LevQ Dw l₂) → Matrix (Fin (Vc D i).rank) (Fin D.R.r) D.host.E) (γ : (Fin (Vc D i).rank → LevQ Dw l₂) → Matrix (Fin (Wc D i).rank) (Fin (Vc D i).rank) D.host.E) (u : (Fin (Vc D i).rank → LevQ Dw l₂) → WO (Vc D i) (Wc D i)), IsRoots l₂ (latR (rank_Wc i) (latG (Wc D i) k)) mk N Y → (∀ q, colsR (rank_Wc i) (γ q) = (δ : ℤ) • Y q ∧ IsFinOf (Vc D i) (Wc D i) (γ q) (u q)) → R.ωP i t (h, k) (R.vP i t) = ((Nat.card (Fin (Vc D i).rank → LevQ Dw l₂) : ℂ))⁻¹ • ∑ᶠ q : Fin (Vc D i).rank → LevQ Dw l₂, hatC l₂ φ q • heisO R.ψ (Vc D i) (Wc D i) (u q) (R.ωP i t (h, k) (R.vacP i)) := by
  first | exact @GlobalTheory.AdTh.MovedDatumCore.moved_datum_core | exact GlobalTheory.AdTh.MovedDatumCore.moved_datum_core | (intros; apply GlobalTheory.AdTh.MovedDatumCore.moved_datum_core <;> assumption)
