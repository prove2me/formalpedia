-- Prove2me | solution 1 for GlobalTheory.TriFrame.readsLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T02:33:32.072101+00:00
-- url     : https://prove2.me/submissions/04fbf764-1d9c-4bde-9e38-933b32c3b3cf

import Mathlib
import Definitions.hex_5b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistPullback
import Definitions.hex_8b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPointsReadLie
import Theorems.hex_7f.hex_09.Thm_GlobalTheory_TriFrame_exists_pair_lie
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.VB GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.Pull GlobalTheory.FieldPtGlue GlobalTheory.ChainPts
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TriFrame
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} [Fact p.Prime] {hp : p.Prime}
  {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW)
namespace GlobalTheory.TriFrame
theorem _root_.solution : ReadsLie z := fun _ _ _ _ h _ hN c _ f hB _ P hP =>
  haveI := isDiscreteValuationRing_V z.Z.i.c hp hW
  haveI := P.iso
  hP.2.elim fun _ hs => (exists_pair_lie hp hW _ _ _ (fun i => z.isGenId_genId hp hW (h i)) c f hB (hP.1 ▸ P.vb)
    (hP.1 ▸ P.vb') P.ψ hN hs.1 hs.2).imp fun _ hQ i => ⟨(hQ i).1, congrArg Vert.Model.toQ (hQ i).2⟩
end GlobalTheory.TriFrame
