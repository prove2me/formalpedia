-- Prove2me | solution 1 for GlobalTheory.TateFin.nondeg_of_perfect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:35:37.529468+00:00
-- url     : https://prove2.me/submissions/5862a3ed-c998-4a15-b1cf-47135e8880e1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_03.hex_42.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_Transport
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_f0.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicProperties
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Theorems.hex_27.hex_b7.Thm_GlobalTheory_Cyc_IsCyc_continuous
import Theorems.hex_0d.hex_62.Thm_GlobalTheory_TateTop_card_dual_le
import Theorems.hex_0e.hex_c5.Thm_GlobalTheory_TateTop_finite_dual
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TateFin
open GlobalTheory.TateTop GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift ReciprocityTheory.Gal ReciprocityTheory.Neutral.Bridge
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.TateFin
theorem _root_.solution {q : ℕ} [NeZero q] (χ : G →* (ZMod q)ˣ) {X N : Type} [AddCommGroup X]
    [AddCommGroup N] [Module (ZMod q) X] [Module (ZMod q) N] [Finite X] [Finite N]
    [TopologicalSpace N] [DiscreteTopology N] (a : G → X → X)
    (rho : Representation (ZMod q) G N) (hrho : ContAction rho) (hD : DualityFor χ rho hrho)
    (β : X →ₗ[ZMod q] N →ₗ[ZMod q] ZMod q)
    (he : ∀ g x y, β (a g x) (rho g y) = (χ g : ZMod q) * β x y)
    (h1 : Function.Injective β) (h2 : Function.Injective β.flip) :
    (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
      (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + rho g (c' h)) →
        ∃ b : G → ZMod q, IsLocallyConstant b ∧
          ∀ g h, β (c g) (rho g (c' h)) = (χ g : ZMod q) * b h - b (g * h) + b g) →
      ∃ x, ∀ g, c g = a g x - x) ∧
    (∀ c' : G → N, IsLocallyConstant c' → (∀ g h, c' (g * h) = c' g + rho g (c' h)) →
      (∀ c : G → X, IsLocallyConstant c → (∀ g h, c (g * h) = c g + a g (c h)) →
        ∃ b : G → ZMod q, IsLocallyConstant b ∧
          ∀ g h, β (c g) (rho g (c' h)) = (χ g : ZMod q) * b h - b (g * h) + b g) →
      ∃ y, ∀ g, c' g = rho g y - y) := by
  have := finite_dual (n := q) (M := X)
  have := finite_dual (n := q) (M := N)
  have hbij : Function.Bijective β := h1.bijective_of_nat_card_le
    ((card_dual_le (n := q) (M := N)).trans ((Nat.card_le_card_of_injective _ h2).trans
      (card_dual_le (n := q) (M := X))))
  let e : X ≃ₗ[ZMod q] TDual (ZMod q) N := LinearEquiv.ofBijective β hbij
  have hea : ∀ g x, e (a g x) = twDual χ rho g (e x) := fun g x => TDual.ext fun m => by
    change β (a g x) m = (χ g : ZMod q) * β x (rho g⁻¹ m)
    rw [← he, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hcup : ∀ (y : Z1 ((twDual χ rho).comp (MonoidHom.id G))) (x : Z1 (rho.comp (MonoidHom.id G))),
      (∃ b : G → ZMod q, IsLocallyConstant b ∧
          ∀ g h, y.1 g (rho g (x.1 h)) = (χ g : ZMod q) * b h - b (g * h) + b g) →
      cupH1H1TwistedDual χ rho (MonoidHom.id G) (hrho.comp' continuous_id) (Submodule.Quotient.mk y)
        (Submodule.Quotient.mk x) = 0 := by
    rintro y x ⟨b, hb, hbe⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨b, hb.continuous, ?_⟩
    funext p
    exact (hbe p.1 p.2).symm
  refine ⟨fun c hc hcc H => ?_, fun c' hc' hcc' H => ?_⟩
  · let y : Z1 ((twDual χ rho).comp (MonoidHom.id G)) := ⟨fun g => e (c g),
      (hc.comp e).continuous, fun g h => by
        beta_reduce
        rw [hcc, map_add, hea]; rfl⟩
    have h0 : (Submodule.Quotient.mk y : H1 ((twDual χ rho).comp (MonoidHom.id G))) = 0 := by
      apply hD.2.2.1.1
      rw [map_zero]
      refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact hcup y x (H x.1 ((IsLocallyConstant.iff_continuous _).2 x.2.1) x.2.2)
    obtain ⟨φ, hφ⟩ := (mem_coboundaries1 _ _).1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
    obtain ⟨x, rfl⟩ := e.surjective φ
    refine ⟨x, fun g => e.injective ?_⟩
    rw [map_sub, hea]
    exact hφ g
  · let x : Z1 (rho.comp (MonoidHom.id G)) := ⟨c', hc'.continuous, hcc'⟩
    have h0 : (Submodule.Quotient.mk x : H1 (rho.comp (MonoidHom.id G))) = 0 := by
      apply hD.2.2.2.1.1
      rw [map_zero]
      refine LinearMap.ext fun y => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      refine hcup y x ?_
      have hy : ∀ g, β (e.symm (y.1 g)) = y.1 g := fun g => e.apply_symm_apply (y.1 g)
      obtain ⟨b, hb, hbe⟩ := H (fun g => e.symm (y.1 g))
        (((IsLocallyConstant.iff_continuous _).2 y.2.1).comp e.symm) fun g h => e.injective (by
          rw [map_add, hea, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
          exact y.2.2 g h)
      refine ⟨b, hb, fun g h => ?_⟩
      rw [← hbe, hy]
      rfl
    have h3 := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact (mem_coboundaries1 _ _).1 h3
end GlobalTheory.TateFin
