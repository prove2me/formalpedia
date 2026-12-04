-- Prove2me | solution 1 for GlobalTheory.PstLine.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:46:03.225377+00:00
-- url     : https://prove2.me/submissions/2017f3f4-e6ce-4d64-b546-2279b4ad407c

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_35.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInduced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.PstLine
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω Gw O)
  {L L' : FinExt l} (hL : L.1 ≤ L'.1) (m : ℕ) (r : ↥Gw →* GL (Fin m) ↥L.1)
namespace GlobalTheory.PstLine
theorem _root_.solution : ∃ (n : ℕ) (e : Fin n → ↥L'.1) (A : Fin n → (Fin m → ↥L'.1) →ₗ[ℚ_[l]] (Fin m → ↥L.1)),
    (∀ i g y, A i (Bw.repE L' (upRep hL m r) g y) = Bw.repE L r g (A i y)) ∧
    ∀ y, ∑ i, e i • incV hL m (A i y) = y := by
  let _ : Algebra ↥L.1 ↥L'.1 := (IntermediateField.inclusion hL).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[l] ↥L.1 ↥L'.1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := L'.2
  have : FiniteDimensional ↥L.1 ↥L'.1 := Module.Finite.of_restrictScalars_finite ℚ_[l] _ _
  let b := finBasis ↥L.1 ↥L'.1
  refine ⟨_, b, fun i => ((b.coord i).restrictScalars ℚ_[l]).compLeft (Fin m), ?_, ?_⟩
  · intro i g y
    funext j
    show b.coord i (∑ k : Fin m, _) = ∑ k : Fin m, _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ∀ (c : ↥L.1) (z : ↥L'.1), (IntermediateField.inclusion hL) c * z = c • z :=
      fun c z => (Algebra.smul_def c z).symm
    show b.coord i ((IntermediateField.inclusion hL) _ * _) = _
    rw [e1, map_smul]
    rfl
  · intro y
    funext j
    have e1 := b.sum_repr (y j)
    rw [Finset.sum_apply]
    conv_rhs => rw [← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    show b i * (IntermediateField.inclusion hL) (b.repr (y j) i) = b.repr (y j) i • b i
    rw [Algebra.smul_def, mul_comm]
    rfl
end GlobalTheory.PstLine
