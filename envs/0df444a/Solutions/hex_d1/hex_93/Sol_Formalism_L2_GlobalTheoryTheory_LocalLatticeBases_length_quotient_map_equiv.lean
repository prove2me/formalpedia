-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.length_quotient_map_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:41.279254+00:00
-- url     : https://prove2.me/submissions/47cb0995-3cd1-41f7-86a8-fff8911fcbf2

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {O M : Type*} [CommRing O] [AddCommGroup M] [Module O M] (e : M ≃ₗ[O] M)
    (A B : Submodule O M) :
    Module.length O (A.map (e : M →ₗ[O] M) ⧸ (B.map (e : M →ₗ[O] M)).comap (A.map (e : M →ₗ[O] M)).subtype) =
      Module.length O (A ⧸ B.comap A.subtype) := by
  refine (Submodule.Quotient.equiv (B.comap A.subtype)
    ((B.map (e : M →ₗ[O] M)).comap (A.map (e : M →ₗ[O] M)).subtype) (e.submoduleMap A) ?_).length_eq.symm
  ext ⟨y, hy⟩
  rw [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨⟨x, hxA⟩, hxB, hxy⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hxB
    have hx : e x = y := congrArg Subtype.val hxy
    exact Submodule.mem_map.2 ⟨x, hxB, hx⟩
  · intro hyB
    obtain ⟨b, hbB, rfl⟩ := Submodule.mem_map.1 hyB
    obtain ⟨a, haA, hab⟩ := Submodule.mem_map.1 hy
    have hab' : a = b := e.injective hab
    subst hab'
    exact ⟨⟨a, haA⟩, hbB, rfl⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
