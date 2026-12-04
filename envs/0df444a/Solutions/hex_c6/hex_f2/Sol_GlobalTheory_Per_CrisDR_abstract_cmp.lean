-- Prove2me | solution 1 for GlobalTheory.Per.CrisDR.abstract_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:34:45.588691+00:00
-- url     : https://prove2.me/submissions/76f7ac5c-e817-4057-ad94-579c79e56caa

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorBcrisToBdR
import Definitions.hex_e9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLeStatement
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Theorems.hex_45.hex_48.Thm_GlobalTheory_Per_CrisDR_eq_zero_of_sum
import Theorems.hex_3a.hex_e8.Thm_GlobalTheory_Per_CrisDR_cmpMap_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.CrisDR
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
namespace GlobalTheory.Per.CrisDR
theorem _root_.solution
    (hT : ∀ (m : ℕ) (x : Fin m → K), LinearIndependent K₀ x →
      ∀ b : Fin m → B, ∑ i, algebraMap K BdR (x i) * PD.ι (b i) = 0 → ∀ i, b i = 0)
    (hfd : FiniteDimensional LL ↥(DdR PD ρ))
    (hle : finrank LL ↥(DdR PD ρ) ≤ finrank Qp K * finrank LL V)
    (hc : IsCrys PD ρ) :
    finrank LL ↥(DdR PD ρ) = finrank Qp K * finrank LL V ∧
      ∀ y ∈ DdR PD ρ, ∃ (m : ℕ) (c : Fin m → K) (d : Fin m → V ⊗[Qp] B), (∀ i, d i ∈ Dcris PD ρ) ∧
        y = ∑ i, mulVdR (K := K) (BdR := BdR) (V := V) (LL := LL) (c i) (ιV PD (LL := LL) (V := V) (d i)) := by
  haveI := PD.finK
  haveI : FiniteDimensional K₀ K := Module.Finite.of_restrictScalars_finite Qp K₀ K
  let x := Module.finBasis K₀ K
  have hinj : Function.Injective (cmpMap PD ρ x) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    funext i
    apply Subtype.ext
    refine eq_zero_of_sum PD (LL := LL) x (hT _ x x.linearIndependent) (fun i => (d i : V ⊗[Qp] B)) ?_ i
    rw [← cmpMap_apply, hd]
    rfl
  haveI hfdS : FiniteDimensional LL (Fin (finrank K₀ K) → ↥(Dcris PD ρ)) :=
    FiniteDimensional.of_injective _ hinj
  have hpos : 0 < finrank K₀ K := finrank_pos
  haveI : FiniteDimensional LL ↥(Dcris PD ρ) :=
    Module.Finite.of_surjective
      (LinearMap.proj (R := LL) (φ := fun _ : Fin (finrank K₀ K) => ↥(Dcris PD ρ)) ⟨0, hpos⟩)
      (fun y => ⟨fun _ => y, rfl⟩)
  have hS : finrank LL (Fin (finrank K₀ K) → ↥(Dcris PD ρ)) = finrank Qp K * finrank LL V := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    unfold IsCrys at hc
    rw [hc, ← finrank_mul_finrank Qp K₀ K]
    ring
  have hge := LinearMap.finrank_le_finrank_of_injective hinj
  have heq : finrank LL ↥(DdR PD ρ) = finrank Qp K * finrank LL V := le_antisymm hle (hS ▸ hge)
  refine ⟨heq, fun y hy => ?_⟩
  have hsurj : Function.Surjective (cmpMap PD ρ x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hS.trans heq.symm)).1 hinj
  obtain ⟨d, hd⟩ := hsurj ⟨y, hy⟩
  refine ⟨_, x, fun i => d i, fun i => (d i).2, ?_⟩
  rw [← cmpMap_apply, hd]
end GlobalTheory.Per.CrisDR
