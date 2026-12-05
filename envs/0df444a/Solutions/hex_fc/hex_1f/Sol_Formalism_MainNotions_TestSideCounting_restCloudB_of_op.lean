-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restCloudB_of_op
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:03:31.620915+00:00
-- url     : https://prove2.me/submissions/b8dcfe62-196b-43e6-9816-192d4cabe2d9

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Theorems.hex_18.hex_d9.Thm_Formalism_L2_G_Model_Aa_inv_mul
import Theorems.hex_6f.hex_32.Thm_Formalism_L2_G_Model_Aa_mul_inv
import Theorems.hex_9d.hex_b2.Thm_Formalism_L2_G_Model_Bm_eq
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_b0.hex_50.Thm_Formalism_L2_G_Model_Lin_smul
import Theorems.hex_03.hex_f8.Thm_Formalism_L2_G_Model_Mx_det
import Theorems.hex_14.hex_f2.Thm_Formalism_L2_G_Model_Th0_inj
import Theorems.hex_83.hex_54.Thm_Formalism_L2_G_Model_bePerfect
import Theorems.hex_9a.hex_ce.Thm_Formalism_L2_G_Model_flat_Ar
import Theorems.hex_4e.hex_66.Thm_Formalism_L2_G_Model_flat_lam
import Theorems.hex_8d.hex_89.Thm_Formalism_L2_G_Model_inA_iff
import Theorems.hex_28.hex_7e.Thm_Formalism_L2_G_Model_inWj_iff
import Theorems.hex_be.hex_64.Thm_Formalism_L2_G_Model_kapR_inj
import Theorems.hex_95.hex_bd.Thm_Formalism_L2_G_Model_key_iff
import Theorems.hex_10.hex_08.Thm_Formalism_L2_G_Model_letterWt_anti
import Theorems.hex_7c.hex_f9.Thm_Formalism_L2_G_Model_lift_eq
import Theorems.hex_9f.hex_ab.Thm_Formalism_L2_G_Model_mem_scale2
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_ec.hex_61.Thm_Formalism_L2_G_Model_pol_of_map
import Theorems.hex_0d.hex_86.Thm_Formalism_L2_G_Model_products_sections_integral
import Theorems.hex_10.hex_bd.Thm_Formalism_L2_G_Model_tens_Le
import Theorems.hex_9a.hex_6f.Thm_Formalism_L2_G_Model_tensor_lattice_twist_eq
import Theorems.hex_a9.hex_f9.Thm_Formalism_L2_G_Model_thF_smul
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_3c.hex_51.Thm_Formalism_MainNotions_Pf14_edge_lattice_mul_of_weight_sum
import Theorems.hex_b6.hex_58.Thm_Formalism_MainNotions_Pf14_flW_dom
import Theorems.hex_97.hex_12.Thm_Formalism_MainNotions_Pf14_isFlat_flW
import Theorems.hex_26.hex_b7.Thm_Formalism_MainNotions_Pf14_lambda_zero_eq_product
import Theorems.hex_de.hex_c5.Thm_Formalism_MainNotions_Pf14_mem_scale
import Theorems.hex_c9.hex_08.Thm_Formalism_MainNotions_Pf14_restW_dom
import Theorems.hex_b5.hex_6f.Thm_Formalism_MainNotions_Pf14_w_ne_zero
import Theorems.hex_a9.hex_27.Thm_Formalism_MainNotions_TestSideCounting_cloudBAt_of_rho
import Theorems.hex_bc.hex_21.Thm_Formalism_MainNotions_TestSideCounting_ontoAll
import Theorems.hex_26.hex_40.Thm_Formalism_MainNotions_TestSideCounting_restPairTop_of
import Theorems.hex_be.hex_43.Thm_Formalism_MainNotions_TestSideCounting_restRhoTop_of_pair
import Theorems.hex_93.hex_53.Thm_Formalism_MainNotions_TestSideCounting_restRho_of_top
import Theorems.hex_0a.hex_fd.Thm_Formalism_MainNotions_TestSideCounting_restSize
import Theorems.hex_51.hex_65.Thm_Formalism_MainNotions_TestSideCounting_subst_SPtrue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
section Gen
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
theorem gen_A (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (hs : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hhs : ∀ x, IsUnit (hs x).det)
    (F : MvPolynomial (S × Fin (m + 1)) (KK O)) (hF : F ∈ Pol (KK O) (m + 1) d) :
    InA (O := O) F ↔
      thF h m vec hs F ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (hs s)) := by
  have hF' := (pol_iff h _ _ _).1 hF
  have key := key_iff O Kf m hm vec d hs hs hhs 1 _ hF'
  simp only [Aa_inv_mul _ _ (hhs _), one_smul] at key
  rw [Lin_one] at key
  rw [inA_iff h]
  constructor
  · rintro ⟨P0, hP0⟩
    obtain ⟨y, hy, hxy⟩ := key.2 ⟨P0, pol_of_map h P0 (hP0 ▸ hF'), hP0⟩
    unfold thF
    rw [hxy]
    exact hy
  · intro hx
    obtain ⟨G, -, hG⟩ := key.1 ⟨_, hx, rfl⟩
    exact ⟨G, hG⟩
end Gen
end Formalism.L2.G.Model
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
section Gen
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
variable [Fact p.Prime]
theorem gen_R (h : HidaSetting p n' W Qq O Kf ι σ j w) (φ : WF p n' ≃+* W) (hφ : IsWittIdent σ φ) (m : ℕ) (hm : 1 ≤ m)
    (r : ℕ) (LL : LiftLetters S) (pos : S → Fin n') (hpos : ∀ x, LL.pos x = ((pos x).val : ℤ)) (d : S → ℕ)
    (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) (hg : IsGLW g)
    (F : MvPolynomial (S × Fin (m + 1)) (KK O)) (hF : F ∈ Pol (KK O) (m + 1) d) (i : ℕ) :
    letI : Algebra (WF p n') O := algOfIdent j φ
    InWjRg p n' O w r LL g F i ↔
      ∃ y ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (LL.vec s)) (Mx ι σ w φ r pos hmat g s)),
        thF h m LL.vec (fun x => la_tw ι σ (pos x).val hmat) F =
          (algebraMap O Kf w ^ ((i : ℤ) - (Avec LL.vec d : ℤ))) • y := by
  letI : Algebra (WF p n') O := algOfIdent j φ
  have hw := w_ne h
  set c := algebraMap O Kf w with hc
  have hF' := (pol_iff h _ _ _).1 hF
  have key := key_iff O Kf m hm LL.vec d (fun x => la_tw ι σ (pos x).val hmat) (Mx ι σ w φ r pos hmat g)
    (Mx_det hw φ r pos hmat hh g hg) (c ^ ((i : ℤ) - (Avec LL.vec d : ℤ))) _ hF'
  unfold thF
  rw [key]
  unfold InWjRg
  rw [inWj_iff h, lift_eq h φ hφ r LL pos hpos g hg]
  have hB : Bm ι σ w φ r LL.vec pos g = fun x => (if LL.vec x then c else 1) •
      (Aa (LL.vec x) (la_tw ι σ (pos x).val hmat)⁻¹ * Aa (LL.vec x) (Mx ι σ w φ r pos hmat g x)) :=
    funext fun x => Bm_eq hw φ r LL.vec pos hmat hh g hg x
  rw [hB, Lin_smul _ _ _ hF']
  have hprod : ∏ x, (if LL.vec x then c else 1) ^ d x = c ^ Avec LL.vec d := by
    unfold Avec
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro x _
    split_ifs <;> simp
  rw [hprod]
  set Z := Lin (fun x => Aa (LL.vec x) (la_tw ι σ (pos x).val hmat)⁻¹ *
    Aa (LL.vec x) (Mx ι σ w φ r pos hmat g x)) (map (kapR h) F) with hZ
  have hZP : Z ∈ Pol Kf (m + 1) d := Lin_Pol _ _ hF'
  have hc0 : c ^ ((i : ℤ) - (Avec LL.vec d : ℤ)) ≠ 0 := zpow_ne_zero _ hw
  constructor
  · rintro ⟨P0, hP0⟩
    have h1 : Z = c ^ ((i : ℤ) - (Avec LL.vec d : ℤ)) • map (algebraMap O Kf) P0 := by
      have h2 := congrArg (fun t => (c ^ Avec LL.vec d)⁻¹ • t) hP0
      simp only [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hw), one_smul] at h2
      rw [h2, zpow_sub₀ hw, zpow_natCast, zpow_natCast]
      congr 1
      field_simp
      rfl
    refine ⟨P0, pol_of_map h P0 ?_, h1⟩
    have h3 : map (algebraMap O Kf) P0 = (c ^ ((i : ℤ) - (Avec LL.vec d : ℤ)))⁻¹ • Z := by
      rw [h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ hZP
  · rintro ⟨G, -, hG⟩
    refine ⟨G, ?_⟩
    rw [hG, smul_smul, zpow_sub₀ hw, zpow_natCast, zpow_natCast]
    congr 1
    field_simp
    rfl
end Gen
end Formalism.L2.G.Model
end
end
section
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
section Gen
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
theorem gen_equiv (h : HidaSetting p n' W Qq O Kf ι σ j w) (m : ℕ) (hm : 1 ≤ m) (vec : S → Bool) (d : S → ℕ)
    (hs : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hhs : ∀ x, IsUnit (hs x).det) :
    ∃ Θ : ↥((Pol (KK O) (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(VS Kf m vec d),
      ∀ F, ((Θ F : ↥(VS Kf m vec d)) : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) =
        thF h m vec hs (F : MvPolynomial (S × Fin (m + 1)) (KK O)) := by
  let f : ↥((Pol (KK O) (m + 1) d).restrictScalars O) →ₗ[O] ↥(VS Kf m vec d) :=
    { toFun := fun F => ⟨thF h m vec hs F.1,
        (mem_tens_dw Kf m hm vec d _).2 ⟨_, Lin_Pol _ _ ((pol_iff h _ _ _).1 F.2), rfl⟩⟩
      map_add' := by
        intro F G
        apply Subtype.ext
        show thF h m vec hs (F.1 + G.1) = thF h m vec hs F.1 + thF h m vec hs G.1
        simp only [thF, map_add]
      map_smul' := by
        intro a F
        apply Subtype.ext
        exact thF_smul h m vec hs a F.1 }
  have hinj : Function.Injective f := by
    intro F G hFG
    have h1 : thF h m vec hs F.1 = thF h m vec hs G.1 := congrArg Subtype.val hFG
    have h2 := Th0_inj Kf m hm vec d _ _ (Lin_Pol _ _ ((pol_iff h _ _ _).1 F.2))
      (Lin_Pol _ _ ((pol_iff h _ _ _).1 G.2)) h1
    have h3 := congrArg (Lin (fun x => Aa (vec x) (hs x))) h2
    rw [Lin_comp, Lin_comp] at h3
    simp only [Aa_inv_mul _ _ (hhs _)] at h3
    rw [Lin_one, Lin_one] at h3
    exact Subtype.ext (map_injective _ (kapR_inj h) h3)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨F1, hF1, rfl⟩ := (mem_tens_dw Kf m hm vec d y).1 hy
    set F2 := Lin (fun x => Aa (vec x) (hs x)) F1 with hF2
    have hcomp : (kapR h).comp (((kap h).symm : Kf ≃ₐ[O] KK O) : Kf →+* KK O) = RingHom.id Kf := by
      ext x
      simp [kapR]
    have hmap : map (kapR h) (map (((kap h).symm : Kf ≃ₐ[O] KK O) : Kf →+* KK O) F2) = F2 := by
      rw [map_map, hcomp, MvPolynomial.map_id]
    refine ⟨⟨map (((kap h).symm : Kf ≃ₐ[O] KK O) : Kf →+* KK O) F2, ?_⟩, ?_⟩
    · show _ ∈ Pol (KK O) (m + 1) d
      rw [pol_iff h, hmap]
      exact Lin_Pol _ _ hF1
    · apply Subtype.ext
      show thF h m vec hs _ = _
      unfold thF
      rw [hmap, hF2, Lin_comp]
      simp only [Aa_mul_inv _ _ (hhs _)]
      rw [Lin_one]
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun F => rfl⟩
end Gen
end Formalism.L2.G.Model
end
end
section
noncomputable section
namespace Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det)
open Formalism.L2.G.Model (thF)
theorem theta_exists (p n' : ℕ) [Fact p.Prime] (W Qq O Kf : Type) [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field Kf] [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
    (hS : HidaSetting p n' W Qq O Kf ι σ j w) (φ : WF p n' ≃+* W) (hφ : IsWittIdent σ φ)
    (m r : ℕ) (vec : Fin n' → Bool) (d : Fin n' → ℕ) (lam0 : Fin n' → Fin (m + 1) → ℤ)
    (hr1 : 1 ≤ r) (hr2 : r < m + 1) (hfl : IsFlat vec d lam0)
    (h : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit h.det) :
    letI : Algebra (WF p n') O := algOfIdent j φ
    ∃ Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf lam0),
      IsFlatIdent ι σ w φ r d lam0 vec h Θ ∧ IsTrueTheta hS d lam0 vec h Θ := by
  open Formalism.L2.G.Model in
  letI : Algebra (WF p n') O := algOfIdent j φ
  have hw := w_ne hS
  have hm : 1 ≤ m := by omega
  have hlam := flat_lam vec d lam0 hfl
  have hV : VS Kf m vec d = Vsp Kf lam0 := by
    unfold VS Vsp
    congr 1
    funext s
    rw [hlam s, if_pos (letterWt_anti _ _ _)]
  obtain ⟨Θ0, hΘ0⟩ := gen_equiv hS m hm vec d (fun x => la_tw ι σ x.val h) (fun x => la_tw_det _ _ _ _ hh)
  let Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf lam0) :=
    Θ0.trans ((LinearEquiv.ofEq _ _ hV).restrictScalars O)
  have hΘ : ∀ F, ((Θ F : ↥(Vsp Kf lam0)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
      thF hS m vec (fun x => la_tw ι σ x.val h) F.1 := fun F => hΘ0 F
  have hH : ∀ Λ : Fin n' → Submodule O (Fin (m + 1) → Kf), Hten O lam0 Λ =
      tensorLat O Kf (fun x => H0 O m (letterWt m (d x) (vec x)) (Λ x)) := by
    intro Λ
    unfold Hten
    congr 1
    funext s
    rw [hlam s]
  refine ⟨Θ, ⟨?_, ?_⟩, hΘ⟩
  · intro F
    rw [gen_A hS m hm vec d (fun x => la_tw ι σ x.val h) (fun x => la_tw_det _ _ _ _ hh) F.1 F.2, ← hΘ F,
      ← tensor_lattice_twist_eq hS m vec d (fun x => x) h hh, ← hH]
    rfl
  · intro g hg e he F i
    have h1 : InWjRg p n' O w r (flatLetters vec) g F.1 i ↔
        ∃ y ∈ tensorLat O Kf (fun s : Fin n' => nablaLTw O Kf m (letterWt m (d s) (vec s))
            (Mx ι σ w φ r (fun x : Fin n' => x) h g s)),
          thF hS m vec (fun x => la_tw ι σ x.val h) F.1 =
            (algebraMap O Kf w ^ ((i : ℤ) - (Avec vec d : ℤ))) • y :=
      gen_R hS φ hφ m hm r (flatLetters vec) (fun x => x) (fun _ => rfl) d h hh g hg F.1 F.2 i
    rw [h1, ← hΘ F, ← tens_Le hS φ m r vec d (fun x => x) h hh g hg e he, ← hH]
    have h2 := mem_scale2 (O := O) (Vsp Kf lam0)
      (Hten O lam0 fun s => LeAt p ι σ w s.val e) (algebraMap O Kf w ^ (i : ℤ))
      (algebraMap O Kf w ^ (-Ar r lam0)) (zpow_ne_zero _ hw) (zpow_ne_zero _ hw) (Θ F)
    have e1 : algebraMap O Kf w ^ (i : ℤ) * algebraMap O Kf w ^ (-Ar r lam0) = algebraMap O Kf w ^
        ((i : ℤ) - (Avec vec d : ℤ)) := by
      rw [← zpow_add₀ hw, ← sub_eq_add_neg, flat_Ar r hr1 hr2 vec d lam0 hfl]
    rw [e1] at h2
    exact h2.symm
end Formalism.MainNotions.Pf14
end
end
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
theorem cloudBStep_of_rho (D : Formalism.BasicNotions.D7) (C CK CLa : ℝ) (hR : RhoStep C CK) : CloudBStep C CK CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ K
    _ _ hk hrk F hF E' hE' nb B hB hli hc e he htgt hm g hhm hg hbasis
  let _ : Algebra (WF p n') O := algOfIdent j φ
  intro FsB hFsB Θ hΘ
  have hkr : orbitWindowCount r de h x + 2 * r ≤ (m + 1) - r := H.2.2.2.2.2.2.2.1
  have hr2 : 2 ≤ r := H.2.1
  have hdom : IsDominant lam0 := H.2.2.2.2.1.2.1
  have hw : algebraMap O Kf w ≠ 0 := w_ne_zero hSet.1
  obtain ⟨Θ', hΘ1, hΘ2⟩ := theta_exists p n' W Qq O Kf ι σ j w hSet.1 φ hφ m r (vecE n') (dT TT lam0) (flW (dT TT lam0))
    (by omega) (by omega) (isFlat_flW _) hm hhm
  have hΘeq : Θ = Θ' := LinearEquiv.ext fun G => Subtype.ext (by rw [hΘ G, hΘ2 G])
  have hFs : ∀ b, Θ (FsB b) ∈ Re p ι σ w r (flW (dT TT lam0)) e := by
    intro b
    have h1 : InWjRg p n' O w r (flatLetters (vecE n')) g (FsB b : MvPolynomial (Fin n' × Fin (m + 1)) (KK O)) 0 := by
      show InWj w (subst p n' O w n' r g (FsB b : MvPolynomial (TV n' (m + 1)) (KK O))) 0
      rw [hFsB b]
      unfold symB toK
      rw [subst_SPtrue w F hF.2.1 hSet.1.even (by omega) hrk hg, ← map_mul]
      intro mm
      exact ⟨coeff mm _, by rw [coeff_map, pow_zero, one_mul]⟩
    have h2 := (hΘ1.2 g hg e hbasis (FsB b) 0).1 h1
    rw [hΘeq]
    obtain ⟨z, hz, hze⟩ := mem_scale.1 h2
    rw [← hze]
    simpa using hz
  refine cloudBAt_of_rho hSet.1 Formalism.L2.G.Model.bePerfect r TT lam0 hdom c0 _ _ e he FsB Θ ?_
    (hR p W Qq O Kf ι σ j w n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ e he htgt hm g hhm hg hbasis
      Θ hΘ)
  intro b s u hs hu
  exact edge_lattice_mul_of_weight_sum D (Formalism.L2.G.Model.products_sections_integral D) p ι σ w hw r (lambda_zero_eq_product TT lam0) (flW_dom _)
    (restW_dom (by omega) TT lam0 hdom) e hu (hFs b) hs
end Formalism.MainNotions.TestSideCounting
end
end
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
theorem restCloudB_of_rho (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : RestRho D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg := by
  intro hA
  obtain ⟨CK, C₁, h1, h2, h3⟩ := h hA
  exact ⟨CK, C₁, h1, h2, fun C hC => cloudBStep_of_rho D C CK CLa (h3 C hC)⟩
end Formalism.MainNotions.TestSideCounting
end
end
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
theorem restCloudB_of_top (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : RestRhoTop D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_rho D CLa Ck Crk Cdeg (restRho_of_top D CLa Ck Crk Cdeg h)
end Formalism.MainNotions.TestSideCounting
end
end
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
theorem restCloudB_of_pair (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h : RestPairTop D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_top D CLa Ck Crk Cdeg (restRhoTop_of_pair D CLa Ck Crk Cdeg h)
end Formalism.MainNotions.TestSideCounting
end
end
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
theorem restCloudB_of_three (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) (hsz : RestSize)
    (hon : OntoAll) : RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_pair D CLa Ck Crk Cdeg (restPairTop_of D CLa Ck Crk Cdeg hop hsz hon)
end Formalism.MainNotions.TestSideCounting
end
end
section
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.MainNotions.G.LatticeSystems (lb_D lb_D_det kp_lamAt_antitone)
theorem restCloudB_of_two (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) (hsz : RestSize) :
    RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_three D CLa Ck Crk Cdeg hop hsz ontoAll
end Formalism.MainNotions.TestSideCounting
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
theorem solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg := by
  exact restCloudB_of_two D CLa Ck Crk Cdeg hop restSize
