-- Prove2me | solution 1 for GlobalTheory.OneForm.lRatMu_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:36.983773+00:00
-- url     : https://prove2.me/submissions/a6ccee9c-ec66-4a15-ba1c-59f58492334a

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_01.hex_7b.Thm_GlobalTheory_OneForm_ratMu_of_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
open Formalism.BasicNotions Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.OneForm
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (R : RealDat D A Ks) (F : Face D A)
    (hM : OneVector A.X F.P0 F.ψ0) (heq : ThetaEquivariant (R.toCx F) (R.gEx F))
    (h2 : R.LIota F) (hr : (R.toCx F).RATmu F.cr false) : R.LRatMu F :=
  fun b => ratMu_of_base hOk R F F b hM heq (h2 false) (h2 b) hr
end GlobalTheory.OneForm
