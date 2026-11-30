-- Prove2me | solution 1 for GlobalTheory.Cut.Check.ccOff_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:19:54.57005+00:00
-- url     : https://prove2.me/submissions/220a4971-d854-4930-a922-d44a67f79edb

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_57.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MatKOSmulOne
import Theorems.hex_8e.hex_7f.Thm_GlobalTheory_Cut_Check_mem_ccOff_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.Check
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {D : D7} (i : D.nd.Loc)
namespace GlobalTheory.Cut.Check
theorem _root_.solution (π : D.nd.X i) : ccOff i Set.univ π = ccAt (D.nd.T i) (D.nd.Z i) π := by
  apply le_antisymm
  · rw [ccOff, Ideal.span_le]
    rintro _ ⟨f, hf, h, rfl⟩
    refine Ideal.mem_map_of_mem ((Pi.evalRingHom (fun _ => D.nd.O i) π).comp (D.nd.T i).val.toRingHom)
      (x := (⟨f, hf⟩ : D.nd.T i)) ?_
    rw [ccIdeal, RingHom.mem_ker]
    funext y
    exact h y.1 trivial y.2
  · rw [ccAt, Ideal.map_le_iff_le_comap]
    intro f hf
    rw [ccIdeal, RingHom.mem_ker] at hf
    exact mem_ccOff_of i f.2 fun x _ hx => congrFun hf ⟨x, hx⟩
end GlobalTheory.Cut.Check
