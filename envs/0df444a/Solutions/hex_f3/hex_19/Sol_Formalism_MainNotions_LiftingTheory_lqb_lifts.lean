-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lqb_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:01.748214+00:00
-- url     : https://prove2.me/submissions/ca86cbe9-a5a7-439e-8920-258fd16ea71d

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_da.hex_3b.Thm_Formalism_MainNotions_LiftingTheory_liftb_ns
import Theorems.hex_98.hex_fb.Thm_Formalism_MainNotions_LiftingTheory_liftb_zero_notMem_JSet
import Theorems.hex_4c.hex_6e.Thm_Formalism_MainNotions_LiftingTheory_liftb_semi
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_32.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_liftb_map_smul
import Theorems.hex_08.hex_95.Thm_Formalism_MainNotions_LiftingTheory_liftb_Qpow_bij
import Theorems.hex_15.hex_da.Thm_Formalism_MainNotions_LiftingTheory_lqb_coker
import Theorems.hex_84.hex_e4.Thm_Formalism_MainNotions_LiftingTheory_lqb_ratSurj
import Theorems.hex_09.hex_37.Thm_Formalism_MainNotions_LiftingTheory_lqb_lifts_abs
import Theorems.hex_1b.hex_86.Thm_Formalism_MainNotions_LiftingTheory_lqb_X_surj
import Theorems.hex_4f.hex_ce.Thm_Formalism_MainNotions_LiftingTheory_lqb_rat
import Theorems.hex_c2.hex_21.Thm_Formalism_CoboundaryTransfers_wachLatticeUnramified_statement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_40.hex_60.Thm_Formalism_MainNotions_LiftingTheory_liftb_gammaX
import Theorems.hex_15.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_liftb_one_add_X_unit
import Theorems.hex_fe.hex_2d.Thm_Formalism_RepresentationBoundsCohomology_N2_phi_map_surjective
import Theorems.hex_c5.hex_97.Thm_Formalism_RepresentationBoundsCohomology_N2_regulator_bound_for_x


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
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (hp : PD.p = ℓ) (u : ℤ_[ℓ]ˣ)
    (hu : algebraMap ℤ_[ℓ] O (u : ℤ_[ℓ]) = ((W.χΓ W.gam : Oˣ) : O))
    (hv : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = W.s)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L) (M : ℕ)
    (g₀ : liftb_Good W T₀ M) (g₁ : liftb_Good W T₁ M) (c2 : IsCrys PD T₂.ρ)
    (hE : lqb_DDLeft W ι π) (hsat : ∀ x : W.DD T₀, W.map ι x ∈ W.N T₁ → x ∈ W.N T₀) (e : ℕ)
    (jumps : Finset ℤ)
    (hQ : ∃ w : LetA O n, W.γA W.gam W.Q = w * W.Q ∧ w - 1 ∈ Ideal.span {W.X})
    (hses : IsSESLat (Qp := Qp) ι π) (hd : Formalism.MainNotions.DeltaInvariantLattices.p2d W ι π M)
    (hCK : ∀ y ∈ W.N T₂, ∃ x ∈ W.N T₁, W.map π x = (PD.p ^ e : ℕ) • y)
    (hj : ∀ a ∈ Formalism.MainNotions.DeltaInvariantLattices.Jumps (PD := PD) T₀, a ∈ jumps)
    (hss : 1 ≤ M → Formalism.MainNotions.DeltaInvariantLattices.SSEig W T₀ (Formalism.MainNotions.DeltaInvariantLattices.invN W T₀ (W.Q ^ M)) (W.N T₀)
      {c | ∃ a ∈ Formalism.MainNotions.DeltaInvariantLattices.Jumps (PD := PD) T₀, ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧
        c = (Formalism.MainNotions.DeltaInvariantLattices.uU W) ^ (-(a + j))})
    (hC : liftb_Complete W T₀) (hR : liftb_RegXQ W T₀) (h6 : Formalism.MainNotions.DeltaInvariantLattices.wachSaturated W T₀) :
    ∀ y z : W.DD T₂, W.Q ^ M • y ∈ W.N T₂ → (∃ m ∈ W.N T₂, z = W.X • m) → (y, z) ∈ W.divisibleCocycles T₂ →
      ∃ y₁ z₁ : W.DD T₁, W.Q ^ M • y₁ ∈ W.N T₁ ∧ (∃ m ∈ W.N T₁, z₁ = W.X • m) ∧
        (y₁, z₁) ∈ W.divisibleCocycles T₁ ∧
        W.map π y₁ = (PD.p ^ (e + Formalism.LIFT.eU PD.p M W.s (JSet jumps M)) : ℕ) • y ∧
        W.map π z₁ = (PD.p ^ (e + Formalism.LIFT.eU PD.p M W.s (JSet jumps M)) : ℕ) • z := by
  subst hp
  obtain ⟨I, hQI, hφI, hI⟩ := hC
  have : IsAdicComplete I ↥(liftb_wach (ℓ := PD.p) W T₀ M g₀).N := hI
  have hγX : (liftb_base (ℓ := PD.p) W).GammaX (u : ℤ_[PD.p]) := by
    obtain ⟨t, ht⟩ := liftb_gammaX W
    refine ⟨t, ?_⟩
    rw [IsScalarTower.algebraMap_apply ℤ_[PD.p] O (LetA O n), hu]
    exact ht
  have hγQ : (liftb_base (ℓ := PD.p) W).GammaQ := by
    obtain ⟨w, hw, hw1⟩ := hQ
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hw1
    have hwt : w = 1 + W.X * t := by rw [mul_comm, ht]; ring
    exact ⟨w, by rw [hwt]; exact liftb_one_add_X_unit W t, ⟨t, hwt⟩, hw⟩
  have h1 := Formalism.RepresentationBoundsCohomology.N2.phi_map_surjective ℤ_[PD.p] (LetA O n) (liftb_base (ℓ := PD.p) W) M (W.DD T₀)
    (liftb_wach (ℓ := PD.p) W T₀ M g₀) I 1 (M + 1)
    ⟨1, by rw [pow_one, mul_one]; exact W.φA_X⟩ (by omega) hQI hφI
  have hRX := Formalism.RepresentationBoundsCohomology.N2.regulator_bound_for_x PD.p (LetA O n) (liftb_base (ℓ := PD.p) W) M (W.DD T₀)
    (liftb_wach (ℓ := PD.p) W T₀ M g₀) hR
  have hRL : ∀ y, (liftb_wach (ℓ := PD.p) W T₀ M g₀).QInv y →
      ((PD.p : ℕ) : ℤ_[PD.p]) • y ∈ (liftb_wach (ℓ := PD.p) W T₀ M g₀).N →
      y ∈ (liftb_wach (ℓ := PD.p) W T₀ M g₀).N := by
    intro y _ hy
    refine h6 y ⟨1, ?_⟩
    rw [pow_one, Nat.cast_smul_eq_nsmul]
    rw [Nat.cast_smul_eq_nsmul] at hy
    exact hy
  have hrat : ∀ y₁ z₁, (liftb_wach (ℓ := PD.p) W T₁ M g₁).C1 y₁ z₁ →
      (∃ d, (liftb_hom (ℓ := PD.p) W ι M g₀ g₁).f d = (liftb_wach (ℓ := PD.p) W T₁ M g₁).d1 y₁ z₁) →
      ∃ k : ℕ, ∃ y₀ z₀, (liftb_wach (ℓ := PD.p) W T₀ M g₀).C1 y₀ z₀ ∧
        (liftb_hom (ℓ := PD.p) W ι M g₀ g₁).f ((liftb_wach (ℓ := PD.p) W T₀ M g₀).d1 y₀ z₀) =
          ((((liftb_base (ℓ := PD.p) W).p : ℕ) : ℤ_[PD.p]) ^ k) •
            (liftb_wach (ℓ := PD.p) W T₁ M g₁).d1 y₁ z₁ := by
    intro y₁ z₁ hC1 hdef
    obtain ⟨k, y₀, z₀, hy₀, hz₀, hk⟩ := lqb_rat W ι π g₁.crys c2 M hE hses hd y₁ z₁ hC1.1 hC1.2 hdef
    exact ⟨k, y₀, z₀, ⟨hy₀, hz₀⟩, by rw [liftb_ns]; exact hk⟩
  have hL := Formalism.CoboundaryTransfers.wachLatticeUnramified_statement PD.p (LetA O n) (liftb_base (ℓ := PD.p) W) M u rfl W.φA_X hγX hγQ
    (W.DD T₀) (W.DD T₁) (lqbD (liftb_hom (ℓ := PD.p) W ι M g₀ g₁)) _ _ _
    (lqbS (liftb_hom (ℓ := PD.p) W ι M g₀ g₁) (lqb_X_surj W T₀) hE.1 hsat) 0 W.s
    (JSet jumps M) W.s_pos W.s_two hv (liftb_zero_notMem_JSet jumps M) h1 hRX
    (liftb_semi W T₀ M g₀ u hu jumps hj hss) hRL
    (lqb_coker _ _ _ _) (lqb_ratSurj _ _ _ _ hrat)
  have hU := lqb_lifts_abs _ _ _ _ _ hL
  intro y z hy hz hyz
  obtain ⟨m, hm, hzm⟩ := hz
  obtain ⟨n₁, hn₁, hπn₁⟩ := hCK _ hy
  obtain ⟨m₁, hm₁, hπm₁⟩ := hCK m hm
  obtain ⟨y₁, hy₁⟩ := (liftb_Qpow_bij W T₁ M).2 n₁
  have hy₁' : W.Q ^ M • y₁ = n₁ := hy₁
  have hπy₁ : W.map π y₁ = (PD.p ^ e : ℕ) • y := by
    apply (liftb_Qpow_bij W T₂ M).1
    change W.Q ^ M • W.map π y₁ = W.Q ^ M • ((PD.p ^ e : ℕ) • y)
    rw [← liftb_map_smul, hy₁', hπn₁, smul_comm]
  have hπz₁ : W.map π (W.X • m₁) = (PD.p ^ e : ℕ) • z := by
    rw [liftb_map_smul, hπm₁, hzm, smul_comm]
  obtain ⟨w, hw, _⟩ := hd hses ((PD.p ^ e : ℕ) • y) ((PD.p ^ e : ℕ) • z)
    (by
      change W.Q ^ M • ((PD.p ^ e : ℕ) • y) ∈ W.N T₂
      rw [smul_comm]
      exact (W.N T₂).smul_of_tower_mem _ hy)
    ⟨(PD.p ^ e : ℕ) • m, (W.N T₂).smul_of_tower_mem _ hm, by
      change W.X • ((PD.p ^ e : ℕ) • m) = _
      rw [hzm, smul_comm]⟩
    ((W.divisibleCocycles T₂).smul_of_tower_mem (PD.p ^ e : ℕ) hyz)
    y₁ (W.X • m₁) (by change W.Q ^ M • y₁ ∈ W.N T₁; rw [hy₁']; exact hn₁) ⟨m₁, hm₁, rfl⟩ hπy₁ hπz₁
  obtain ⟨y', z', ⟨⟨hy', hz'⟩, hd'⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hU y₁ (W.X • m₁)
    ⟨by change W.Q ^ M • y₁ ∈ W.N T₁; rw [hy₁']; exact hn₁, m₁, hm₁, rfl⟩ ⟨w, hw⟩
  have ha' : W.map ι a = y' - (((PD.p : ℕ) : ℤ_[PD.p]) ^
      (0 + Formalism.LIFT.eU PD.p M W.s (JSet jumps M))) • y₁ := ha
  have hb' : W.map ι b = z' - (((PD.p : ℕ) : ℤ_[PD.p]) ^
      (0 + Formalism.LIFT.eU PD.p M W.s (JSet jumps M))) • (W.X • m₁) := hb
  rw [liftb_ns, zero_add] at ha' hb'
  refine ⟨y', z', hy', hz', (liftb_mem_Z1D W T₁ y' z').2 hd', ?_, ?_⟩
  · have : y' = W.map ι a + (PD.p ^ Formalism.LIFT.eU PD.p M W.s (JSet jumps M) : ℕ) • y₁ := by
      rw [ha']; abel
    rw [this, map_add, hE.2, zero_add, map_nsmul, hπy₁, smul_smul, ← pow_add, add_comm]
  · have : z' = W.map ι b + (PD.p ^ Formalism.LIFT.eU PD.p M W.s (JSet jumps M) : ℕ) • (W.X • m₁) := by
      rw [hb']; abel
    rw [this, map_add, hE.2, zero_add, map_nsmul, hπz₁, smul_smul, ← pow_add, add_comm]
end Formalism.MainNotions.LiftingTheory
