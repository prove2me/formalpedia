-- Prove2me | solution 1 for PositivityTheory.KB.MeanLatticeAction.countable_latS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:21.886511+00:00
-- url     : https://prove2.me/submissions/0e53a864-40c4-4df2-88f5-63e784194319

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_a6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MeanLatticeAction
theorem _root_.solution : Countable (latS L N) := by
  haveI : Countable (𝓞 L) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  haveI : Countable (Matrix (Fin N) (Fin N) (𝓞 L)) :=
    inferInstanceAs (Countable (Fin N → Fin N → 𝓞 L))
  haveI : Countable (Matrix.SpecialLinearGroup (Fin N) (𝓞 L)) := by
    unfold Matrix.SpecialLinearGroup; infer_instance
  unfold latS
  exact (MonoidHom.pi fun w => Matrix.SpecialLinearGroup.map (embO (L := L) w)).rangeRestrict_surjective.countable
end PositivityTheory.KB.MeanLatticeAction
