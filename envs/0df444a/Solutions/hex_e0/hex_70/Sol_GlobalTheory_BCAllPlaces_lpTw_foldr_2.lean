-- Prove2me | solution 2 for GlobalTheory.BCAllPlaces.lpTw_foldr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:46:11.336486+00:00
-- url     : https://prove2.me/submissions/75870b09-72b5-46cc-ad13-ac2df5b49127

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist
import Theorems.hex_f0.hex_8a.Thm_GlobalTheory_BCGal_lpTw_lpZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
noncomputable section
open GlobalTheory GlobalTheory.BCAllPlaces
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.TwistLG GlobalTheory.BCGal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace GlobalTheory.BCAllPlaces
theorem _root_.solution {α : Type} (L : α → ∀ w, A.LP w) (w : PlE H) (c : ℝ) (xs : List α) :
    A.lpTw (xs.foldr (fun x acc => A.lpSum (L x w) acc) (A.lpZero w)) c =
      xs.foldr (fun x acc => A.lpSum (A.lpTw (L x w) c) acc) (A.lpZero w) := by
  induction xs with
  | nil => exact lpTw_lpZero N A w c
  | cons x xs ih => rw [List.foldr_cons, List.foldr_cons, A.lpTw_sum, ih]
end GlobalTheory.BCAllPlaces
