-- Prove2me | Theorems.hex_3d.hex_da.Thm_GlobalTheory_AmpleBig_exists_isLocalFn_mul
-- name    : GlobalTheory.AmpleBig.exists_isLocalFn_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:12:35.999938+00:00
-- url     : https://prove2.me/theorems/3ddab3b3-9397-56ec-bebd-77554dc57209
-- title:
--   Ample Big: exists is Local Fn mul
-- statement:
--   The Ample Big construction uses the exists is Local Fn mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLeGlobalSectionsDimLineBundlePow.lean#L127-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPowLeGlobalSectionsDimLineBundlePow.lean#L127-L140

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
open GlobalTheory
open GlobalTheory.AmpleBig
variable {X : Scheme.{0}} {L : LB X}

theorem GlobalTheory.AmpleBig.exists_isLocalFn_mul [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) {q : ℕ}
    (s : (lbPow L q).Sec) (J : PUnit → L.ι) {e : ℕ} (y : Fin e → Γ(X, nonzeroLocus s)) :
    ∃ a, 1 ≤ a ∧ ∀ i, IsLocalFn (inf_le_right : nonzeroLocus s ⊓ powChart L J ≤ powChart L J)
      (q * a) (resG X inf_le_right (powFn s J) ^ a * resG X inf_le_left (y i)) := by sorry
