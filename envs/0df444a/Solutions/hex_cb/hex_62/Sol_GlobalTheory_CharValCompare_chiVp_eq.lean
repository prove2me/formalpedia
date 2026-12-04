-- Prove2me | solution 1 for GlobalTheory.CharValCompare.chiVp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:21:32.221257+00:00
-- url     : https://prove2.me/submissions/dd805f51-00b7-469a-96ed-ec606c5d737a

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CharValCompare_idTo_eq
import Theorems.hex_64.hex_8d.Thm_GlobalTheory_CharValCompare_char_det_rank_one_lattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7} {X : Fields} (s : Seam D X) {χ : TaylorLogMetric.IdE D → ℂ}
variable {s}
namespace GlobalTheory.CharValCompare
theorem _root_.solution (P : HeightOneSpectrum (𝓞 X.E)) : CharacterValuation.chiVp s χ P = CharacterValuation.chiDet s χ (CharacterValuation.vpLat P) := by
  rw [CharacterValuation.chiVp, idTo_eq]
  exact (char_det_rank_one_lattice _).symm
end GlobalTheory.CharValCompare
