-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.hecke_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:18.468745+00:00
-- url     : https://prove2.me/submissions/fed7034e-05e0-44f1-9885-641ec33a8928

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_ca.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_NormSqLeSum
import Definitions.hex_ba.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_HkIterContOn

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {Y H E : Type} [Group H] [MulAction H Y] [AddCommGroup E] [Module ℝ E] (τ : GK L N →* H)
    (q : GK L N) (f : Y → E) (y : Y) :
    hecke (toK L N) τ q f y = mn (Sg q) fun c => f (τ (q * toK L N (Quotient.out c)) • y) := rfl
end PositivityTheory.KB.JoinReconstruction
