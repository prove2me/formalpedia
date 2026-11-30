-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Comp.Coord.mem_mapQ_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:56:19.239997+00:00
-- url     : https://prove2.me/submissions/b1b703d4-e7fd-458e-8ff7-931da59c562d

import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Theorems.hex_00.hex_86.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_mapQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions Formalism.L2.Herm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E} {N : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Comp
namespace Coord
theorem _root_.solution (K : Coord hc S n) (co : S.V ≃ₗ[E] (Fin N → E)) (X : Submodule (𝓞 E) S.V) (y : S.V) :
    co y ∈ mapQ (K.Q co) (K.lat X) ↔ y ∈ X := by
  rw [mem_mapQ]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    have h1 : K.Q co *ᵥ (K.κ x) = co y := h
    rw [K.Q_mulVec, LinearEquiv.symm_apply_apply] at h1
    rwa [← co.injective h1]
  · intro hy
    exact ⟨K.κ y, ⟨y, hy, rfl⟩, by rw [K.Q_mulVec, LinearEquiv.symm_apply_apply]⟩
end Coord
end Formalism.L2.GlobalTheoryTheory.Comp
