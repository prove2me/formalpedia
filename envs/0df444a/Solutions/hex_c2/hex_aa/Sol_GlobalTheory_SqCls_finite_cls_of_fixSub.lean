-- Prove2me | solution 1 for GlobalTheory.SqCls.finite_cls_of_fixSub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:04:59.337682+00:00
-- url     : https://prove2.me/submissions/76f64278-4755-426a-949c-915cf48f12ca

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryTorusNormClassesAtAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.SqCls
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
theorem solution (P : PPol σ r) (k : Type) [CommRing k] [Algebra F k]
    (h : Finite ((fixSub P k)ˣ ⧸ (powMonoidHom 2 : (fixSub P k)ˣ →* (fixSub P k)ˣ).range)) : Finite (Cls P k) := by
  classical
  have hfix : ∀ x : plusUnits P k, sigR k (star' P) (x.1 : k ⊗[F] Fld P) = x.1 := fun x =>
    congrArg Units.val x.2
  let φ : (fixSub P k)ˣ →* plusUnits P k :=
    { toFun := fun u => ⟨Units.map (fixSub P k).val.toMonoidHom u, Units.ext u.1.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hφ : Function.Surjective φ := by
    intro x
    have h1 := hfix x
    have h2 := hfix x⁻¹
    refine ⟨⟨⟨x.1.1, h1⟩, ⟨(x⁻¹ : plusUnits P k).1.1, h2⟩, Subtype.ext ?_, Subtype.ext ?_⟩, ?_⟩
    · simp
    · simp
    · ext; rfl
  let ψ : (fixSub P k)ˣ →* Cls P k := (QuotientGroup.mk' _).comp φ
  have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hφ
  have hsq : (powMonoidHom 2 : (fixSub P k)ˣ →* (fixSub P k)ˣ).range ≤ ψ.ker := by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    show (QuotientGroup.mk (φ (u ^ 2)) : plusUnits P k ⧸ (norms P k).subgroupOf (plusUnits P k)) = 1
    rw [QuotientGroup.eq_one_iff, map_pow, Subgroup.mem_subgroupOf]
    refine ⟨(φ u).1, ?_⟩
    ext
    simp only [MonoidHom.mul_apply, MonoidHom.id_apply, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      RingHom.toMonoidHom_eq_coe, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    rw [hfix (φ u), sq]
  exact Finite.of_surjective (QuotientGroup.lift _ ψ hsq) (by
    intro q
    obtain ⟨u, rfl⟩ := hψ q
    exact ⟨QuotientGroup.mk u, rfl⟩)
