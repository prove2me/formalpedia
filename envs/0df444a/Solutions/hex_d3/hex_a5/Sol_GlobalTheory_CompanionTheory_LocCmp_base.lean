-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:04.196155+00:00
-- url     : https://prove2.me/submissions/78e7b72e-2195-4c42-9976-23bf0f28c90b

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_d8.hex_0a.Thm_GlobalTheory_CompanionTheory_LocCmp_mapH_bij_of_res
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_d7.hex_57.Thm_CrystallineSemistableComparison_P_initial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (m : QMor Φ Φ' c) (E : Frame Φ 0) (E' : Frame Φ' 0) (e : E.D ⟶ m.G.obj E'.D) (B : IdF Φ'.A)
    (hB : ∀ T, c.S T ≤ B.S T)
    (hb : Function.Bijective fun x : Φ.A.obj E.D => (m.o B hB).τ E'.D ((Φ.A.map e).hom x)) (j : ℕ) :
    Function.Bijective ((m.o B hB).pull j) := by
  refine mapH_bij_of_res (m.o B hB).hom _ _ (((m.o B hB).τ E'.D).comp ((CH.modF Φ.A).map e).hom) hb ?_
    (CrystallineSemistableComparison.P.initial (CH.modF Φ.A) E.D E.initial) (CrystallineSemistableComparison.P.initial (sq (IdF.top Φ'.A) B) E'.D E'.initial) j
  intro x
  funext s
  have h1 : E.initial.to (m.G.obj (s.obj (Fin.last 0))) = e ≫ m.G.map (E'.initial.to (s.obj (Fin.last 0))) := E.initial.hom_ext _ _
  change (m.o B hB).τ _ (((CH.modF Φ.A).map (E.initial.to (m.G.obj (s.obj (Fin.last 0))))).hom x) =
    ((sq (IdF.top Φ'.A) B).map (E'.initial.to (s.obj (Fin.last 0)))).hom ((m.o B hB).τ _ (((CH.modF Φ.A).map e).hom x))
  rw [h1, ← (m.o B hB).nat, Functor.map_comp]
  rfl
end GlobalTheory.CompanionTheory.LocCmp
