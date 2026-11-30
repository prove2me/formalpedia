-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Comp.Coord.exists_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:45.45681+00:00
-- url     : https://prove2.me/submissions/45aebfb8-2506-4864-9a19-5635dbec1317

import Definitions.hex_0d.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_ExistsUnitaryOneDetEq
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_c3.hex_fe.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MajDual
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Theorems.hex_f0.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_Comp_Coord_mem_lat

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
open Formalism.UG Formalism.UG.CS Formalism.UG.P Formalism.BasicNotions
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
variable {hc : CMData F E} {S : HSpace E}
namespace Formalism.L2.GlobalTheoryTheory.Comp
namespace Coord
theorem _root_.solution (K : Coord hc S n) {M : Submodule (𝓞 E) (n → E)} (hM : IsLat M) :
    ∃ L : Submodule (𝓞 E) S.V, Submodule.IsLattice E L ∧ K.lat L = M := by
  refine ⟨M.map ((K.κ.symm : (n → E) →ₗ[E] S.V).restrictScalars (𝓞 E)), ⟨(Module.Finite.iff_fg.1 hM.1).map _, ?_⟩, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have h1 : K.κ x ∈ Submodule.span E (M : Set (n → E)) := by rw [hM.2]; trivial
    have h2 : K.κ.symm (K.κ x) ∈ (Submodule.span E (M : Set (n → E))).map (K.κ.symm : (n → E) →ₗ[E] S.V) := ⟨_, h1, rfl⟩
    rw [LinearEquiv.symm_apply_apply, Submodule.map_span] at h2
    exact h2
  · ext y
    rw [K.mem_lat]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have : z = y := K.κ.symm.injective hzy
      rwa [← this]
    · intro hy
      exact ⟨y, hy, rfl⟩
end Coord
end Formalism.L2.GlobalTheoryTheory.Comp
