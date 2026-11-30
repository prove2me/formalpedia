-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.exists_basis_of_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:22.787366+00:00
-- url     : https://prove2.me/submissions/14cad543-12e4-4129-bc9a-dcee0eee5a18

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {n M m : ℕ} [NeZero M]
    (hm : 0 < m) (u : (Fin n → ZMod M) → (Fin n → ZMod M) → Rˣ) (t : (Fin n → ZMod M) → V)
    (hr : ∀ a b, t a = (u a b : R) • t (a + m • b)) (hs : Submodule.span R (Set.range t) = ⊤)
    (hd : Module.finrank R V = m ^ n) :
    ∃ B : Module.Basis (Fin n → Fin m) R V, (∀ e, B e = t fun i => (e i : ℕ)) ∧
      ∀ a, t a = ((u (fun i => ((a i).val % m : ℕ)) (fun i => ((a i).val / m : ℕ)))⁻¹ : Rˣ) •
        B fun i => ⟨(a i).val % m, Nat.mod_lt _ hm⟩ := by
  have key : ∀ a : Fin n → ZMod M, t a = ((u (fun i => ((a i).val % m : ℕ)) (fun i => ((a i).val / m : ℕ)))⁻¹ : Rˣ) •
      t fun i => ((a i).val % m : ℕ) := fun a => by
    rw [hr (fun i => ((a i).val % m : ℕ)) (fun i => ((a i).val / m : ℕ)), ← Units.smul_def, inv_smul_smul]
    refine congrArg t (funext fun i => ?_)
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  have hs' : ⊤ ≤ Submodule.span R (Set.range fun e : Fin n → Fin m => t fun i => (e i : ℕ)) := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨(a i).val % m, Nat.mod_lt _ hm⟩, rfl⟩)
  exact ⟨Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank hs' (by simp [hd])) hs',
    fun e => Module.Basis.mk_apply _ _ _, fun a => by rw [Module.Basis.mk_apply]; exact key a⟩
end GlobalTheory.ThetaCoord
