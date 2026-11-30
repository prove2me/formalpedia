-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.lattice_model_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:08:15.342951+00:00
-- url     : https://prove2.me/submissions/f8481a91-aa62-438b-8562-3f300d2ff87a

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_29.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_LongestElementTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (W0 R n).map f = W0 S n := by
  ext i j; simp only [W0, Matrix.map_apply, PEquiv.toMatrix_apply]; split_ifs <;> simp
end PI.UnitaryGroupMassFormula.HwConjInf
