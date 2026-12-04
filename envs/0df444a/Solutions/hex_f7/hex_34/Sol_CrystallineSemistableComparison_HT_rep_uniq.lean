-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.rep_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:42.191649+00:00
-- url     : https://prove2.me/submissions/70746327-f90a-426c-a55f-5cdee4aeb24e

import Mathlib
import Definitions.hex_30.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KProps
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {a b : IdF A} {n : ℕ} {z : ∀ s : ComposableArrows C n, A.obj (s.obj (Fin.last n))}
    {c c' : CH.H (sq a b) n} (hc : Rep a b z c) (hc' : Rep a b z c') : c = c' := by
  obtain ⟨f, hf, rfl, hv⟩ := hc
  obtain ⟨f', hf', rfl, hv'⟩ := hc'
  have : f = f' := funext fun s => Subtype.ext ((hv s).trans (hv' s).symm)
  subst this; rfl
end CrystallineSemistableComparison.HT
