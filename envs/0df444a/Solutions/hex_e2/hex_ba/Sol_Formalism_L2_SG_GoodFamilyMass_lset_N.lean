-- Prove2me | solution 1 for Formalism.L2.SG.GoodFamilyMass.lset_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:30:12.156798+00:00
-- url     : https://prove2.me/submissions/e4b61a58-829d-4733-8b9d-e97e394b0fd8

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Theorems.hex_4f.hex_c2.Thm_Formalism_L2_SG_GoodFamilyMass_mkW_eq_iff
import Theorems.hex_bf.hex_5c.Thm_Formalism_L2_SG_GoodFamilyMass_N_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
namespace Formalism.L2.SG.GoodFamilyMass
theorem _root_.solution {n : V ≃ₗ[E] V} (hn : n ∈ Fr.N) (Λ : Submodule M.L.O V) (w : H.Wb Fr.f) :
    w ∈ H.Lset Λ Fr.f ↔ w ∈ H.Lset (img n Λ) Fr.f := by
  constructor
  · rintro ⟨x, hxΛ, rfl⟩
    obtain ⟨h1, h2⟩ := N_perp Fr hn x.2
    refine ⟨⟨n x, h1⟩, ⟨x, hxΛ, rfl⟩, ?_⟩
    rw [mkW_eq_iff]
    exact h2
  · rintro ⟨y, ⟨x, hxΛ, hxy⟩, rfl⟩
    have hni : n⁻¹ ∈ Fr.N := Fr.N.inv_mem hn
    obtain ⟨h1, h2⟩ := N_perp Fr hni y.2
    have hx : (n⁻¹ : V ≃ₗ[E] V) y = x := by
      rw [LinearEquiv.coe_inv, ← hxy]
      exact n.symm_apply_apply x
    refine ⟨⟨x, hx ▸ h1⟩, hxΛ, ?_⟩
    rw [mkW_eq_iff]
    show x - (y : V) ∈ H.X Fr.f
    rw [← hx]
    exact h2
end Formalism.L2.SG.GoodFamilyMass
