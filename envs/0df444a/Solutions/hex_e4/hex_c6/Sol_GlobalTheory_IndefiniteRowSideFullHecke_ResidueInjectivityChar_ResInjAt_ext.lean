-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar.ResInjAt.ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:36:28.271949+00:00
-- url     : https://prove2.me/submissions/eb1ff6f7-c823-4e45-8484-ecbdb3e8a807

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_7b.hex_ea.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueInjectivityChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar
namespace ResInjAt
theorem _root_.solution {R : RealDat D A Ks} (h : ResInjAt R) (i : Fin D.R.m) {U U' : MMap (R.MW i (sg0 D A))}
    (hU : U ∈ R.Wall i (sg0 D A)) (hU' : U' ∈ R.Wall i (sg0 D A))
    (e : ∀ v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ, U (fun ρ => v ρ) = U' (fun ρ => v ρ)) : U = U' := by
  refine sub_eq_zero.1 (h i _ (Submodule.sub_mem _ hU hU') fun v => ?_)
  rw [MultilinearMap.sub_apply, e v, sub_self]
end ResInjAt
end GlobalTheory.IndefiniteRowSideFullHecke.ResidueInjectivityChar
