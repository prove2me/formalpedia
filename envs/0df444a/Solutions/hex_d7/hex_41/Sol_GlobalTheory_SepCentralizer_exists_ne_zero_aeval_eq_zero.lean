-- Prove2me | solution 1 for GlobalTheory.SepCentralizer.exists_ne_zero_aeval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:21:22.265664+00:00
-- url     : https://prove2.me/submissions/b1b0cf41-699c-4e19-89cc-ba6e93074d01

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepCentralizer
namespace GlobalTheory.SepCentralizer
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : Module.End K V) (p : K[X]) (hp : Irreducible p)
    (hdvd : p ∣ g.charpoly) : ∃ w : V, w ≠ 0 ∧ aeval g p w = 0 := by
  by_contra hcon
  push_neg at hcon
  have hinj : Function.Injective (aeval g p) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    exact hcon w hw0 hw
  have hunit : IsUnit (aeval g p) :=
    (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let gL : Module.End L (L ⊗[K] V) := Module.End.baseChangeHom K L V g
  have hgL : gL = g.baseChange L := rfl
  have hroot : gL.charpoly.IsRoot (AdjoinRoot.root p) := by
    rw [hgL, LinearMap.charpoly_baseChange, IsRoot.def, eval_map_algebraMap]
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  obtain ⟨v, hv⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly gL _).2 hroot).exists_hasEigenvector
  have h1 : aeval gL (p.map (algebraMap K L)) v = 0 := by
    rw [Module.End.aeval_apply_of_hasEigenvector hv, eval_map_algebraMap, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self, zero_smul]
  have h2 : aeval gL (p.map (algebraMap K L)) = Module.End.baseChangeHom K L V (aeval g p) := by
    rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  have h3 : IsUnit (Module.End.baseChangeHom K L V (aeval g p)) := hunit.map _
  rw [h2] at h1
  have h4 := ((Module.End.isUnit_iff _).1 h3).1
  exact hv.2 (h4 (by rw [h1, map_zero]))
end GlobalTheory.SepCentralizer
