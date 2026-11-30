-- Prove2me | solution 1 for UpperTheory.V.Hi.ordFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:40:38.684917+00:00
-- url     : https://prove2.me/submissions/b08e9723-f5b7-4a1e-8766-0ded62824bd1

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
import Definitions.hex_a4.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsOrdinaryProjectorOfEventuallyPeriodic
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsLinearPreimageOfSuccessiveApproximation
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsAdicLimitMemAutomorphicSpace
import Definitions.hex_39.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_UOperatorPowEventuallyInvariantModPow
import Definitions.hex_bc.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFiniteIwahoriDoubleCosetRepresentatives
import Definitions.hex_82.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemValInOfInvariantAndValuesMemPow
import Definitions.hex_19.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsSectionAutomorphicSpaceWithPrescribedValue
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Theorems.hex_19.hex_77.Thm_UpperTheory_V_Hi_ordStruct
import Theorems.hex_ae.hex_b8.Thm_UpperTheory_V_Hi_spStab
import Theorems.hex_62.hex_ed.Thm_UpperTheory_V_Hi_uOpMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
namespace UpperTheory.V.Hi
theorem _root_.solution :
    ∀ (Γ Ga Gp : Type) [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) (A : Type) [CommRing A] [IsCNL A] (m : ℕ) (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ), X.I.ContChar θ → ∀ U, X.FinLevel U → X.Free τ θ U → Module.Finite A (X.Ord τ θ U) ∧ Module.Free A (X.Ord τ θ U) ∧ ∀ a ∈ X.I.P, Set.BijOn (X.U A m a) (X.Ord τ θ U) (X.Ord τ θ U) := by
  intro Γ Ga Gp _ _ _ X A _ _ m τ θ hθ U hU hF
  obtain ⟨hfin, hfree, hbij, -, -⟩ := ordStruct X τ θ hθ U hU hF
  refine ⟨hfin, hfree, fun a ha => ?_⟩
  have hmaps : ∀ b ∈ X.I.P, ∀ f ∈ X.Ord τ θ U, X.U A m b f ∈ X.Ord τ θ U :=
    fun b hb f hf => ((spStab Γ Ga Gp X A m τ θ hθ).2.2.2.1 U b hb).2 f hf
  have hfixN : ∀ f ∈ X.Ord τ θ U, f ∈ fixd (X.rp A m) X.I.N := by
    intro f hf
    have hSp : f ∈ X.Sp τ θ U := (Submodule.mem_inf.mp hf).1
    have hAmb : f ∈ X.Amb m θ := (Submodule.mem_inf.mp hSp).1
    exact hAmb.2.1
  have hmul : ∀ b ∈ X.I.P, ∀ c ∈ X.I.P, ∀ f ∈ X.Ord τ θ U,
      X.U A m b (X.U A m c f) = X.U A m (b * c) f :=
    fun b hb c hc f hf => (uOpMul Gp X.I A _ (X.rp A m) b c hb hc f (hfixN f hf)).2.1
  have hone : ∀ f ∈ X.Ord τ θ U, X.U A m 1 f = f :=
    fun f hf => (uOpMul Gp X.I A _ (X.rp A m) 1 1 X.I.P.one_mem X.I.P.one_mem f (hfixN f hf)).2.2.1
  have hpow : ∀ k : ℕ, ∀ f ∈ X.Ord τ θ U, (X.U A m X.I.z ^ k) f = X.U A m (X.I.z ^ k) f := by
    intro k
    induction k with
    | zero => intro f hf; simp [hone f hf]
    | succ k ih =>
      intro f hf
      rw [pow_succ', Module.End.mul_apply, ih f hf,
        hmul _ X.I.z_mem _ (X.I.P.pow_mem X.I.z_mem k) f hf, ← pow_succ']
  obtain ⟨k, hk⟩ := X.I.exists_pow_mul_inv_mem a ha
  set b := X.I.z ^ k * a⁻¹ with hbdef
  have hzk : X.I.z ^ k = b * a := by rw [hbdef]; group
  have hab : a * b = b * a := X.I.comm a (X.I.P_le a ha) b (X.I.P_le b hk)
  have hbijk : Set.BijOn (X.U A m X.I.z ^ k) (X.Ord τ θ U) (X.Ord τ θ U) := by
    rw [Module.End.coe_pow]
    exact hbij.iterate k
  refine ⟨fun f hf => hmaps a ha f hf, ?_, ?_⟩
  · intro f hf g hg hfg
    apply hbijk.injOn hf hg
    rw [hpow k f hf, hpow k g hg, hzk, ← hmul b hk a ha f hf, ← hmul b hk a ha g hg]
    exact congrArg (X.U A m b) hfg
  · intro g hg
    obtain ⟨h, hh, rfl⟩ := hbijk.surjOn hg
    refine ⟨X.U A m b h, hmaps b hk h hh, ?_⟩
    rw [hmul a ha b hk h hh, hab, ← hzk, hpow k h hh]
end UpperTheory.V.Hi
