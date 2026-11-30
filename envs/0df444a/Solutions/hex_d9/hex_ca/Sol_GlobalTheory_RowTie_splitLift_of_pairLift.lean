-- Prove2me | solution 1 for GlobalTheory.RowTie.splitLift_of_pairLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:04:21.224361+00:00
-- url     : https://prove2.me/submissions/027962f0-1513-4236-ab0b-ae07003789c1

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_7b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitLiftOfPairLift
import Theorems.hex_07.hex_ab.Thm_GlobalTheory_RowTie_pairs_of_thetaLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowTie
namespace GlobalTheory.RowTie
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (A : NAut N)
    (i : N.Loc), GlobalTheory.RowTie.PairLift N A i → GlobalTheory.ThetaExh.SplitLift N A i :=
  fun _ _ _ N A i h σ P hθ => h σ P (pairs_of_thetaLift N A i σ P hθ)
end GlobalTheory.RowTie
