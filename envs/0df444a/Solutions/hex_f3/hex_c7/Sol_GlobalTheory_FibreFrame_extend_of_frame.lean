-- Prove2me | solution 1 for GlobalTheory.FibreFrame.extend_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:46.853012+00:00
-- url     : https://prove2.me/submissions/f6002954-7958-41df-ac5a-149e02aa5c2b

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
import Theorems.hex_dc.hex_f1.Thm_GlobalTheory_FibreFrame_fib_fst
import Theorems.hex_67.hex_62.Thm_GlobalTheory_FibreFrame_fib_snd
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_FibreFrame_exists_chart
import Theorems.hex_6e.hex_54.Thm_GlobalTheory_FibreFrame_le_preimage_of_field
import Theorems.hex_36.hex_7b.Thm_GlobalTheory_FibreFrame_le_preimage_of_ev
import Theorems.hex_dc.hex_d6.Thm_GlobalTheory_FibreFrame_exists_coeff
import Theorems.hex_86.hex_97.Thm_GlobalTheory_AnArc_exists_isConvLine
import Theorems.hex_64.hex_02.Thm_GlobalTheory_AnArc_hasSum_coeff_FSum
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_95.hex_df.Thm_GlobalTheory_Conv_ev_eq_of_hasSum
import Theorems.hex_b6.hex_32.Thm_GlobalTheory_Conv_exists_le_preimage_inclusion
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_FibreFrame_rep_comb
import Theorems.hex_50.hex_48.Thm_GlobalTheory_FibreFrame_sval_comb
import Theorems.hex_d9.hex_4b.Thm_GlobalTheory_FibreFrame_sval_spMap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibreFrame
namespace GlobalTheory.FibreFrame
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
    {S : Scheme.{0}} {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S} (Φ : GenPts A t y) (Γ : Germs)
    (Ψ : SpecPts Φ Γ) (hA : AnFin A) (hR : Φ.Rational) (j : ℕ) [NeZero j] {V : S.Opens} (hy : ⊤ ≤ y ⁻¹ᵁ V) {N : ℕ}
    (β : ∀ (R : Type) [CommRing R] (y : Sp R ⟶ S), ⊤ ≤ y ⁻¹ᵁ V → Fin N → SecP t.PP.L (pullback.fst t.G.hom y) j)
    (hc : ∀ (R : Type) [CommRing R] (y : Sp R ⟶ S) (hy : ⊤ ≤ y ⁻¹ᵁ V) (R' : Type) [CommRing R'] (y' : Sp R' ⟶ S)
      (hy' : ⊤ ≤ y' ⁻¹ᵁ V) (C : Type) [CommRing C] (q : Sp C ⟶ pullback t.G.hom y) (q' : Sp C ⟶ pullback t.G.hom y')
      (i : Fin N) (k : t.PP.L.ι), q ≫ pullback.fst _ _ = q' ≫ pullback.fst _ _ →
      ⊤ ≤ (q ≫ pullback.fst _ _) ⁻¹ᵁ t.PP.L.U k → ArcPts.sval (β R y hy i) q k = ArcPts.sval (β R' y' hy' i) q' k)
    (hβ : ∀ (R : Type) [CommRing R] (y : Sp R ⟶ S) (hy : ⊤ ≤ y ⁻¹ᵁ V) (s : SecP t.PP.L (pullback.fst t.G.hom y) j),
      ∃! c, Rep (pullback.snd t.G.hom y) (β R y hy) s c) :
    ∃ T' ≥ Ψ.T, ∀ (w : ℂ) (hw : Ψ.T < w.im), T' < w.im → ∃ σt : A.X → ((Fin A.gB → ℂ) → ℂ) → SecP t.PP.L (pullback.fst t.G.hom (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT)) j, (∀ α, ∀ th ∈ A.Theta j α, ∀ (q : Over.mk (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⟶ t.G) (q' : Over.mk y ⟶ t.G) jj, spMap (Γ.R w).val.toRingHom ≫ q.left = q'.left → ⊤ ≤ q.left ⁻¹ᵁ t.PP.L.U jj → ((sval (σt α th) (fib q) jj : Γ.R w) : ℂ⸨X⸩) = sval (Φ.sig j α th) (fib q') jj) ∧ ∃ σ₀ : A.X → ((Fin A.gB → ℂ) → ℂ) → SecP t.PP.L (pullback.fst t.G.hom (Ψ.yw w)) j, (∀ α th (q : Over.mk (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⟶ t.G) (q₀ : Over.mk (Ψ.yw w) ⟶ t.G) jj, q₀.left = spMap (Γ.ev w).toRingHom ≫ q.left → ⊤ ≤ q₀.left ⁻¹ᵁ t.PP.L.U jj → sval (σ₀ α th) (fib q₀) jj = Γ.ev w (sval (σt α th) (fib q) jj)) ∧ (∀ α, ∀ th ∈ A.Theta j α, ∀ v, HasVal (σ₀ α th) (fib (Ψ.pi w v)) (fun jj => Ψ.fr w jj v) (A.Sum j α th w v)) ∧ ∀ s : SecP t.PP.L (pullback.fst t.G.hom (Ψ.yw w)) j, ∃ (n : ℕ) (r : Fin n → ℂ) (α : Fin n → A.X) (th : Fin n → (Fin A.gB → ℂ) → ℂ), (∀ i, th i ∈ A.Theta j (α i)) ∧ ∀ (q₀ : Over.mk (Ψ.yw w) ⟶ t.G) jj, ⊤ ≤ q₀.left ⁻¹ᵁ t.PP.L.U jj → sval s (fib q₀) jj = ∑ i, r i * sval (σ₀ (α i) (th i)) (fib q₀) jj := by
  have hb : ∀ {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') {z : Sp R ⟶ S} {z' : Sp R' ⟶ S}
      (hz : ⊤ ≤ z ⁻¹ᵁ V) (hz' : ⊤ ≤ z' ⁻¹ᵁ V) (q : Over.mk z ⟶ t.G) (q' : Over.mk z' ⟶ t.G) (i k),
      spMap ρ ≫ q.left = q'.left → ⊤ ≤ q.left ⁻¹ᵁ t.PP.L.U k →
      ArcPts.sval (β R' z' hz' i) (fib q') k = ρ (ArcPts.sval (β R z hz i) (fib q) k) := by
    intro R R' _ _ ρ z z' hz hz' q q' i k hq hk
    rw [← sval_spMap _ ρ _ (by rw [fib_fst]; exact hk)]
    refine hc _ _ _ _ _ _ _ _ _ i k (by rw [Category.assoc, fib_fst, fib_fst, hq]) ?_
    rw [fib_fst, ← hq]
    exact fun p _ => hk (x := spMap ρ p) trivial
  obtain ⟨T₂, a, ha, n, α, th, g, hth, hg⟩ := exists_coeff Φ hA (hβ _ y hy) fun i v c hv => by
    obtain ⟨x', hx'⟩ := hR.1 v
    obtain ⟨k, hk⟩ := exists_chart t.PP.isLB (Φ.x v).left
    have hy' : ⊤ ≤ (x' ≫ t.G.hom) ⁻¹ᵁ V := le_preimage_of_field (algebraMap Conv.convLaurent ℂ⸨X⸩) (by
      rw [← Category.assoc, hx', Over.w (Φ.x v)]; exact hy)
    have e := hb (algebraMap Conv.convLaurent ℂ⸨X⸩) hy' hy (Over.homMk x' rfl) (Φ.x v) i k hx'
      (le_preimage_of_field (algebraMap Conv.convLaurent ℂ⸨X⸩) (hx'.symm ▸ hk :))
    rw [hv k (by rw [fib_fst]; exact hk)] at e
    rw [eq_div_of_mul_eq (pow_ne_zero j ((Φ.frm v).1 k hk).ne_zero) e]
    exact div_mem (Subtype.property _) (pow_mem (hR.2 v k hk) j)
  obtain ⟨T₁, h₁, hT₁⟩ := Conv.exists_le_preimage_inclusion Ψ.yT (U := V)
    (le_preimage_of_field (algebraMap Conv.convLaurent ℂ⸨X⸩) (by
      rw [← Category.assoc, ← spMap_comp]
      exact Ψ.yT_gen.symm ▸ hy))
  obtain ⟨T₀, hT₀⟩ := A.exists_isConvLine
  refine ⟨max T₁ (max T₂ T₀), h₁.trans (le_max_left _ _), fun w hw hw' => ?_⟩
  obtain ⟨w₁, w₂, w₀⟩ : T₁ < w.im ∧ T₂ < w.im ∧ T₀ < w.im := by simpa only [max_lt_iff] using hw'
  have hyt : ⊤ ≤ (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⁻¹ᵁ V := by
    have e : (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom =
        (Subalgebra.inclusion (Γ.le T₁ w w₁)).toRingHom.comp
          (Subalgebra.inclusion (Conv.halfRing_mono h₁) : Conv.halfRing Ψ.T →+* Conv.halfRing T₁) := rfl
    rw [e, spMap_comp, Category.assoc]
    exact fun p _ => hT₁ (x := spMap _ p) trivial
  have hyw : ⊤ ≤ Ψ.yw w ⁻¹ᵁ V := by
    have e : (Conv.ev Ψ.T w hw).toRingHom =
        (Γ.ev w).toRingHom.comp (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom :=
      RingHom.ext fun r => (Γ.ev_eq _ _ hw r).symm
    rw [Ψ.yw_eq w hw, e, spMap_comp, Category.assoc]
    exact fun p _ => hyt (x := spMap _ p) trivial
  let i₂ := Subalgebra.inclusion (Γ.le T₂ w w₂)
  let σt := fun α th => comb (pullback.snd _ _) (fun i => i₂ (a α th i)) (β _ _ hyt)
  let σ₀ := fun α th => comb (pullback.snd _ _) (fun i => Γ.ev w (i₂ (a α th i))) (β _ _ hyw)
  have H₁ : ∀ α, ∀ th ∈ A.Theta j α,
      ∀ (q : Over.mk (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⟶ t.G) (q' : Over.mk y ⟶ t.G) k,
      spMap (Γ.R w).val.toRingHom ≫ q.left = q'.left → ⊤ ≤ q.left ⁻¹ᵁ t.PP.L.U k →
      ((ArcPts.sval (σt α th) (fib q) k : Γ.R w) : ℂ⸨X⸩) = ArcPts.sval (Φ.sig j α th) (fib q') k := by
    intro α th h q q' k hq hk
    rw [sval_comb _ _ _ _ _ (fib_snd q) (by rw [fib_fst]; exact hk), ha α th h _ _ _ k (fib_snd q')
      (by rw [fib_fst, ← hq]; exact fun p _ => hk (x := spMap _ p) trivial), AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb _ hyt hy q q' i k hq hk]; rfl
  have H₂ : ∀ α th (q : Over.mk (spMap (Subalgebra.inclusion (Γ.le Ψ.T w hw)).toRingHom ≫ Ψ.yT) ⟶ t.G)
      (q₀ : Over.mk (Ψ.yw w) ⟶ t.G) k, q₀.left = spMap (Γ.ev w).toRingHom ≫ q.left → ⊤ ≤ q₀.left ⁻¹ᵁ t.PP.L.U k →
      ArcPts.sval (σ₀ α th) (fib q₀) k = Γ.ev w (ArcPts.sval (σt α th) (fib q) k) := by
    intro α th q q₀ k hq hk
    have hk' : ⊤ ≤ q.left ⁻¹ᵁ t.PP.L.U k := le_preimage_of_ev Γ w (hq ▸ hk :)
    rw [sval_comb _ _ _ _ _ (fib_snd q) (by rw [fib_fst]; exact hk'),
      sval_comb _ _ _ _ _ (fib_snd q₀) (by rw [fib_fst]; exact hk), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hb _ hyt hyw q q₀ i k hq.symm hk', map_mul]; rfl
  refine ⟨σt, H₁, σ₀, H₂, fun α th h v k hk => ?_, fun s => ?_⟩
  · rw [fib_fst] at hk
    have hk' : ⊤ ≤ (Ψ.xt w hw v).left ⁻¹ᵁ t.PP.L.U k := le_preimage_of_ev Γ w (Ψ.pi_eq w hw v ▸ hk :)
    have hm : A.FSum j α th v ∈ Conv.halfRing T₀ := fun _ hw => (AnArc.hasSum_coeff_FSum hT₀ h hw v).summable
    have hs : Conv.ev T₀ w w₀ ⟨_, hm⟩ = A.Sum j α th w v :=
      Conv.ev_eq_of_hasSum w₀ _ (AnArc.hasSum_coeff_FSum hT₀ h w₀ v)
    have e : ArcPts.sval (σt α th) (fib (Ψ.xt w hw v)) k =
        Subalgebra.inclusion (Γ.le T₀ w w₀) ⟨_, hm⟩ * Ψ.τt w v k ^ j := by
      apply Subtype.ext
      rw [H₁ α th h _ _ k (Ψ.xt_gen w hw v) hk', Φ.val j α th h v k (by
        rw [fib_fst, ← Ψ.xt_gen w hw v]; exact fun p _ => hk' (x := spMap _ p) trivial), ← Ψ.τt_gen w hw v k hk']
      rfl
    rw [H₂ α th _ _ k (Ψ.pi_eq w hw v) hk, e, map_mul, map_pow, Γ.ev_eq T₀ w w₀, hs]
    rfl
  · obtain ⟨c, hc, -⟩ := hβ _ _ hyw s
    refine ⟨n, fun b => ∑ i, c i * Γ.ev w (i₂ (g i b)), α, th, hth, fun q₀ k hk => ?_⟩
    have hk' : ⊤ ≤ (fib q₀ ≫ pullback.fst _ _) ⁻¹ᵁ t.PP.L.U k := by rw [fib_fst]; exact hk
    have e : ∀ l, c l = ∑ b, (∑ i, c i * Γ.ev w (i₂ (g i b))) * Γ.ev w (i₂ (a (α b) (th b) l)) := fun l => by
      calc c l = ∑ i, c i * Γ.ev w (i₂ ((Pi.single i 1 : Fin N → _) l)) := by
            simp [Pi.single_apply, apply_ite]
        _ = _ := by
            simp only [← hg, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
            exact Finset.sum_comm
    have := (rep_comb (pullback.snd _ _) (fun b => σ₀ (α b) (th b)) fun b => ∑ i, c i * Γ.ev w (i₂ (g i b)))
    exact ((hc _ _ _ k (fib_snd q₀) hk').trans (by simp only [← e])).trans
      (((this.trans fun b => rep_comb _ _ _) _ _ _ k (fib_snd q₀) hk').symm.trans (this _ _ _ k (fib_snd q₀) hk'))
end GlobalTheory.FibreFrame
