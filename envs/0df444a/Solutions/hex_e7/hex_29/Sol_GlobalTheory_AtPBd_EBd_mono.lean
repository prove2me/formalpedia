-- Prove2me | solution 1 for GlobalTheory.AtPBd.EBd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:24:19.272179+00:00
-- url     : https://prove2.me/submissions/62d2d126-9002-496b-8284-c6f9e6a13192

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.AtPBd
namespace EBd
theorem _root_.solution {n : ℕ} {M : Matrix (Fin n) (Fin n) (PadicAlgCl p)} {a b : ℝ} (h : EBd M a) (hab : a ≤ b) :
    EBd M b := fun i j => (h i j).trans hab
end EBd
end GlobalTheory.AtPBd
