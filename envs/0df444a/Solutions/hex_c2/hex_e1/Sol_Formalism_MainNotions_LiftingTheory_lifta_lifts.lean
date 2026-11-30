-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifta_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:21:04.79653+00:00
-- url     : https://prove2.me/submissions/5498e5b4-992b-4eae-a2d2-d709b1a35a89

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_04.hex_26.Thm_Formalism_MainNotions_LiftingTheory_liftb_aeval_mem
import Theorems.hex_49.hex_93.Thm_Formalism_MainNotions_LiftingTheory_liftb_aeval_res
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_41.hex_f3.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___spec_7b04f26ea967
import Theorems.hex_11.hex_50.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta____cancel_60db67ff708a
import Theorems.hex_b7.hex_bf.Thm_Formalism_MainNotions_LiftingTheory_lifta_semiO
import Theorems.hex_6d.hex_14.Thm_Formalism_MainNotions_LiftingTheory_lifta_core
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_9d.hex_40.Thm_Formalism_MainNotions_LiftingTheory_lifta_inv_of_q
import Theorems.hex_80.hex_b3.Thm_Formalism_MainNotions_LiftingTheory_lifta_ratSurj
import Theorems.hex_44.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lifta_exists_c
import Theorems.hex_e0.hex_9c.Thm_Formalism_MainNotions_LiftingTheory_lifta_JSet_eq
import Theorems.hex_65.hex_86.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta___Inv_d4b2a6db7fbc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] O]
attribute [local instance] liftb_modZ liftb_towZO liftb_towZA
attribute [local instance] lifta_towZ
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (hA : CaseA W) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = 1) (h9 : P9π₀ W)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
    (Mi hi : ZMod n → ℕ)
    (g₀ : lifta_Good W T₀ (Mmax n Mi)) (g₁ : lifta_Good W T₁ (Mmax n Mi))
    (g₂ : lifta_Good W T₂ (Mmax n Mi))
    (hE : liftb_DDExact W ι π) (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π (Mmax n Mi))
    (d : O) (hd1 : d * (W.DelF.card : O) = 1) (hm0 : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₀ W.π₀)
    (hCK : ∀ y ∈ W.NΔ T₂, ∃ x ∈ W.NΔ T₁, W.map π x = (PD.p ^ e : ℕ) • y)
    (c0 : IsCrys PD T₀.ρ) (hJ0 : JumpsLet W T₀ Mi hi) (hD : coreDss W) (jumps : Finset ℤ)
    (hj : jumpSet W T₀ (Mmax n Mi) (Mmax n hi) ⊆ jumps)
    (hC : lifta_Complete W T₀) (h6 : Formalism.MainNotions.DeltaInvariantLattices.wachSaturated W T₀) :
    ∀ y z : W.DD T₂, qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₂ → (∃ m ∈ W.NΔ T₂, z = W.π₀ • m) →
      (y, z) ∈ W.divisibleCocycles T₂ →
      ∃ y₁ z₁ : W.DD T₁, qp W ^ (Mmax n Mi) • y₁ ∈ W.NΔ T₁ ∧ (∃ m ∈ W.NΔ T₁, z₁ = W.π₀ • m) ∧
        (y₁, z₁) ∈ W.divisibleCocycles T₁ ∧
        W.map π y₁ = (PD.p ^ (e + eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi))) : ℕ) • y ∧
        W.map π z₁ = (PD.p ^ (e + eUA PD.p (Mmax n Mi) (JSet jumps (Mmax n Mi))) : ℕ) • z := by
  subst hp
  have R := lifta_ring_of W h9
  obtain ⟨I, hQI, hφI, hI⟩ := hC
  have : IsAdicComplete I ↥(lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N := hI
  obtain ⟨cE, hcE⟩ := R.πU.exists_right_inv
  obtain ⟨c, hc⟩ := lifta_exists_c u hv
  have hPhi : (lifta_base (ℓ := PD.p) W R).PhiX (PD.p - 1) := by
    obtain ⟨t, ht, h⟩ := R.φπ
    exact ⟨⟨t, ht⟩, Subtype.ext h⟩
  have hγX : (lifta_base (ℓ := PD.p) W R).GammaX ((u : ℤ_[PD.p]) ^ (PD.p - 1)) := by
    obtain ⟨t, ht, h⟩ := R.γπ
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    change W.γA W.gam W.π₀ =
      W.π₀ * (algebraMap ℤ_[PD.p] (LetA O n) ((u : ℤ_[PD.p]) ^ (PD.p - 1)) + W.π₀ * t)
    rw [IsScalarTower.algebraMap_apply ℤ_[PD.p] O (LetA O n), map_pow, hu]
    exact h
  have hU : Units.map (algebraMap ℤ_[PD.p] O).toMonoidHom u = W.χΓ W.gam := Units.ext hu
  have hcO : ∀ x : ℤ, ((PD.p : ℕ) : O) * algebraMap ℤ_[PD.p] O (c x) =
      1 - (((W.χΓ W.gam) ^ (-x) : Oˣ) : O) := by
    intro x
    have h := congrArg (algebraMap ℤ_[PD.p] O) (hc x)
    rw [map_mul, map_natCast, map_sub, map_one] at h
    rw [h, ← hU, ← map_zpow]
    rfl
  have hstabN : ∀ x ∈ W.NΔ T₀, lifta_δ W T₀ cE x ∈ W.NΔ T₀ := by
    intro x hx
    obtain ⟨x', hx', h⟩ := g₀.γN x hx
    have : lifta_δ W T₀ cE x = x' := by
      apply lifta_π₀_cancel W T₀ cE hcE
      rw [lifta_δ_spec W T₀ cE hcE, h]
    rw [this]
    exact hx'
  have hSemi : Formalism.RepresentationBoundsCohomology.N2.SemiA (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀)
      ((lifta_δ W T₀ cE).restrictScalars ℤ_[PD.p]) c jumps := by
    intro y hy
    have hy' : qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₀ := hy
    have hyΔ := lifta_inv_of_q W R T₀ (Mmax n Mi) y hy'.2
    change Polynomial.aeval ((lifta_δ W T₀ cE).restrictScalars ℤ_[PD.p]) _ y ∈ W.NΔ T₀
    rw [liftb_aeval_res, Polynomial.map_prod]
    have h0 := lifta_semiO W T₀ cE hcE hA hD Mi hi c0 hJ0 (fun x => algebraMap ℤ_[PD.p] O (c x)) hcO
      (Mmax n Mi) y hy'.1 hyΔ
    have hsub : ((jumpSet W T₀ (Mmax n Mi) (Mmax n hi)) ×ˢ Finset.Icc (1 : ℤ) (Mmax n Mi)).image
        (fun p : ℤ × ℤ => p.1 + p.2) ⊆ Formalism.RepresentationBoundsCohomology.N2.eigSet jumps (Mmax n Mi) :=
      Finset.image_subset_image (Finset.product_subset_product hj (Finset.Subset.refl _))
    obtain ⟨R', hR'⟩ := Finset.prod_dvd_prod_of_subset _ _
      (fun x : ℤ => (Polynomial.X - Polynomial.C (algebraMap ℤ_[PD.p] O (c x)) : Polynomial O)) hsub
    have hmap : ∏ j ∈ Formalism.RepresentationBoundsCohomology.N2.eigSet jumps (Mmax n Mi),
        (Polynomial.X - Polynomial.C (c j)).map (algebraMap ℤ_[PD.p] O) =
        ∏ j ∈ Formalism.RepresentationBoundsCohomology.N2.eigSet jumps (Mmax n Mi),
          (Polynomial.X - Polynomial.C (algebraMap ℤ_[PD.p] O (c j)) : Polynomial O) :=
      Finset.prod_congr rfl (fun j _ => by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])
    rw [hmap, hR', mul_comm, map_mul, Module.End.mul_apply]
    refine liftb_aeval_mem (W.NΔ T₀) _ hstabN R' _ ⟨h0, ?_⟩
    exact liftb_aeval_mem (lifta_Inv W T₀) _ (lifta_δ_Inv W R T₀ cE hcE) _ y hyΔ
  have hZ : ∀ y, (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).QInv y →
      ((PD.p : ℕ) : ℤ_[PD.p]) • y ∈ (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N →
      y ∈ (lifta_wach (ℓ := PD.p) W R T₀ (Mmax n Mi) g₀).N := by
    intro y hyQ hy
    have hyQ' : qp W ^ (Mmax n Mi) • y ∈ W.NΔ T₀ := hyQ
    have hy' : ((PD.p : ℕ) : ℤ_[PD.p]) • y ∈ W.NΔ T₀ := hy
    refine ⟨h6 y ⟨1, ?_⟩, lifta_inv_of_q W R T₀ (Mmax n Mi) y hyQ'.2⟩
    rw [pow_one, Nat.cast_smul_eq_nsmul]
    have := hy'.1
    rw [Nat.cast_smul_eq_nsmul] at this
    exact this
  have hL := lifta_core PD.p hA.2.2 ↥W.AΔ (lifta_base (ℓ := PD.p) W R) (Mmax n Mi) u jumps c rfl hPhi
    hγX hv hc (W.DD T₀) (W.DD T₁) (W.DD T₂) _ _ _
    (lifta_ses (ℓ := PD.p) W R ι π (Mmax n Mi) g₀ g₁ g₂ hE hsat)
    ((lifta_δ W T₀ cE).restrictScalars ℤ_[PD.p]) I (lifta_δ_spec W T₀ cE hcE) (hQI _) hφI hZ hSemi e
    (by
      intro y hy
      obtain ⟨x, hx, hxe⟩ := hCK y hy
      exact ⟨x, hx, by rw [liftb_ns]; exact hxe⟩)
    (lifta_ratSurj W R hA.2.1 ι π (Mmax n Mi) g₀ g₁ g₂ hE hsat e hses hd d hd1 h9 hm0 hCK)
  intro y z hy hz hyz
  obtain ⟨y₁, z₁, ⟨⟨hy₁, hz₁⟩, hd₁⟩, e1, e2⟩ := hL y z ⟨⟨hy, hz⟩, (liftb_mem_Z1D W T₂ y z).1 hyz⟩
  rw [lifta_JSet_eq] at e1 e2
  refine ⟨y₁, z₁, hy₁, hz₁, (liftb_mem_Z1D W T₁ y₁ z₁).2 hd₁, ?_, ?_⟩
  · rw [← liftb_ns (R := ℤ_[PD.p])]; exact e1
  · rw [← liftb_ns (R := ℤ_[PD.p])]; exact e2
end Formalism.MainNotions.LiftingTheory
