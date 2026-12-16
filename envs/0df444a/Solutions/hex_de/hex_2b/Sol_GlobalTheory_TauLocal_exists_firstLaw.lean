-- Prove2me | solution 1 for GlobalTheory.TauLocal.exists_firstLaw
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:36:58.806679+00:00
-- url     : https://prove2.me/submissions/db5a5d3f-8205-4758-907e-96c94b67451f

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {X U : Type} [AddCommGroup X] [CommGroup U]
theorem _root_.solution (θ : X → X → U) (h0 : ∀ a, θ 0 a = 1) (hs : ∀ a b, θ a b = θ b a)
    (hc : ∀ a a' a'', θ (a + a') a'' * θ a a' = θ a (a' + a'') * θ a' a'') {I : Type} (b : Module.Basis I ℤ X)
    (m : I → U) : ∃ f : X → U, (∀ a a', f (a + a') * θ a a' = f a * f a') ∧ ∀ i, f (b i) = m i := by
  classical
  let f : X → X → U := fun x y => (θ x y)⁻¹
  have hsym : ∀ a b, f a b = f b a := fun a b => by simp only [f, hs a b]
  have hcoc : ∀ a b c, f (a + b) c * f a b = f a (b + c) * f b c := by
    intro a b c
    simp only [f]
    rw [← mul_inv, ← mul_inv, hc a b c]
  have h0 : ∀ x, f 0 x = f 0 0 := by
    intro x
    have := hcoc 0 0 x
    simp only [zero_add] at this
    exact (mul_left_cancel this).symm
  let E := {p : U × X // True}
  letI : Mul E := ⟨fun p q => ⟨(p.1.1 * q.1.1 * f p.1.2 q.1.2, p.1.2 + q.1.2), trivial⟩⟩
  letI : One E := ⟨⟨((f 0 0)⁻¹, 0), trivial⟩⟩
  letI : Inv E := ⟨fun p => ⟨((p.1.1)⁻¹ * (f p.1.2 (-p.1.2))⁻¹ * (f 0 0)⁻¹, -p.1.2), trivial⟩⟩
  have hext : ∀ p q : E, p.1.1 = q.1.1 → p.1.2 = q.1.2 → p = q :=
    fun p q h1 h2 => Subtype.ext (Prod.ext h1 h2)
  have assoc : ∀ p q r : E, p * q * r = p * (q * r) := by
    intro p q r
    apply hext
    · show p.1.1 * q.1.1 * f p.1.2 q.1.2 * r.1.1 * f (p.1.2 + q.1.2) r.1.2
        = p.1.1 * (q.1.1 * r.1.1 * f q.1.2 r.1.2) * f p.1.2 (q.1.2 + r.1.2)
      have hc := hcoc p.1.2 q.1.2 r.1.2
      calc p.1.1 * q.1.1 * f p.1.2 q.1.2 * r.1.1 * f (p.1.2 + q.1.2) r.1.2
          = p.1.1 * q.1.1 * r.1.1 * (f (p.1.2 + q.1.2) r.1.2 * f p.1.2 q.1.2) := by ac_rfl
        _ = p.1.1 * q.1.1 * r.1.1 * (f p.1.2 (q.1.2 + r.1.2) * f q.1.2 r.1.2) := by rw [hc]
        _ = _ := by ac_rfl
    · show p.1.2 + q.1.2 + r.1.2 = p.1.2 + (q.1.2 + r.1.2)
      exact add_assoc _ _ _
  have one_mul' : ∀ p : E, 1 * p = p := by
    intro p
    apply hext
    · show (f 0 0)⁻¹ * p.1.1 * f 0 p.1.2 = p.1.1
      rw [h0 p.1.2, mul_comm (f 0 0)⁻¹, inv_mul_cancel_right]
    · show 0 + p.1.2 = p.1.2
      exact zero_add _
  have inv_mul' : ∀ p : E, p⁻¹ * p = 1 := by
    intro p
    apply hext
    · show (p.1.1)⁻¹ * (f p.1.2 (-p.1.2))⁻¹ * (f 0 0)⁻¹ * p.1.1 * f (-p.1.2) p.1.2 = (f 0 0)⁻¹
      rw [hsym (-p.1.2) p.1.2]
      calc (p.1.1)⁻¹ * (f p.1.2 (-p.1.2))⁻¹ * (f 0 0)⁻¹ * p.1.1 * f p.1.2 (-p.1.2)
          = (f 0 0)⁻¹ * ((p.1.1)⁻¹ * p.1.1) * ((f p.1.2 (-p.1.2))⁻¹ * f p.1.2 (-p.1.2)) := by ac_rfl
        _ = (f 0 0)⁻¹ := by simp
    · show -p.1.2 + p.1.2 = 0
      exact neg_add_cancel _
  have comm : ∀ p q : E, p * q = q * p := by
    intro p q
    apply hext
    · show p.1.1 * q.1.1 * f p.1.2 q.1.2 = q.1.1 * p.1.1 * f q.1.2 p.1.2
      rw [hsym p.1.2 q.1.2, mul_comm p.1.1]
    · show p.1.2 + q.1.2 = q.1.2 + p.1.2
      exact add_comm _ _
  letI G : CommGroup E := { Group.ofLeftAxioms assoc one_mul' inv_mul' with mul_comm := comm }
  let s : X →ₗ[ℤ] Additive E := b.constr ℤ (fun i => Additive.ofMul (⟨(m i, b i), trivial⟩ : E))
  let π : Additive E →+ X := AddMonoidHom.mk' (fun e => (Additive.toMul e).1.2) (fun _ _ => rfl)
  have hπs : π.toIntLinearMap ∘ₗ s = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, s, Module.Basis.constr_basis, LinearMap.id_apply]
    rfl
  have hπs' : ∀ x, (Additive.toMul (s x)).1.2 = x := fun x => LinearMap.congr_fun hπs x
  refine ⟨fun x => (Additive.toMul (s x)).1.1, ?_, ?_⟩
  · intro a c
    have hadd : Additive.toMul (s (a + c)) = Additive.toMul (s a) * Additive.toMul (s c) := by
      rw [map_add]; rfl
    have h1 : (Additive.toMul (s (a + c))).1.1
        = (Additive.toMul (s a)).1.1 * (Additive.toMul (s c)).1.1 * f a c := by
      rw [hadd]
      show (Additive.toMul (s a)).1.1 * (Additive.toMul (s c)).1.1
          * f (Additive.toMul (s a)).1.2 (Additive.toMul (s c)).1.2 = _
      rw [hπs' a, hπs' c]
    simp only
    rw [h1]
    simp only [f, inv_mul_cancel_right]
  · intro i
    simp only [s, Module.Basis.constr_basis]
    rfl
