-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:09.379345+00:00
-- url     : https://prove2.me/submissions/7c97e800-12e3-4b74-b078-32838cc65e2a

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_61.hex_23.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNatLin
import Theorems.hex_28.hex_3b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExists
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {Q : Type*} [AddCommGroup Q] [Module R Q] {I : Ideal R}, OrdAdm M I → OrdAdm N I → ∀ {U : Module.End R M} {V : Module.End R N} {W : Module.End R Q} (f : M →ₗ[R] N) (g : N →ₗ[R] Q) (hf : ∀ x, f (U x) = V (f x)) (hg : ∀ x, g (V x) = W (g x)), Function.Exact f g → Function.Exact (ordMap (A' := R) f hf) (ordMap (A' := R) g hg) := by
  intro R _ M _ _ N _ _ Q _ _ I hM hN U V W f g hf hg hx y
  haveI := hN.complete
  obtain ⟨a1, a2, -, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists hM U
  obtain ⟨b1, b2, -, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists hN V
  have hn := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin a1 b1 f hf
  constructor
  · intro hy
    obtain ⟨x, hx'⟩ := (hx y).1 (congrArg Subtype.val hy)
    refine ⟨⟨ordProj I U x, a2.le ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
    have h2 : (y : N) ∈ LinearMap.range (ordProj I V) := b2.ge y.2
    obtain ⟨z, hz⟩ := h2
    have := LinearMap.congr_fun hn x
    simp only [LinearMap.comp_apply] at this
    rw [coe_ordMap, this, hx', ← hz]
    exact LinearMap.congr_fun b1.idem.eq z
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((hx _).2 ⟨x, rfl⟩)
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
