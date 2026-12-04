-- Prove2me | Theorems.hex_0e.hex_b7.Thm_GlobalTheory_DiffVanish_interNum_cons_of_cls_eq_add
-- name    : GlobalTheory.DiffVanish.interNum_cons_of_cls_eq_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:08:58.650065+00:00
-- url     : https://prove2.me/theorems/0eb701cb-adda-5a40-abab-c7630f08b550
-- title:
--   Diff Vanish: inter Num cons of cls eq add
-- statement:
--   The Diff Vanish construction uses the inter Num cons of cls eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L263-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L263-L270

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Theorems.hex_c6.hex_34.Thm_GlobalTheory_interNum_cons_of_cls_eq_add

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules} {d : ℕ}
  {ι : Type} [Fintype ι] {L : ι → LB X} {M A B : LB X}
open GlobalTheory.DiffVanish
variable (h : DiffVanish (d + 1) (chiPic k F))
include h

theorem GlobalTheory.DiffVanish.interNum_cons_of_cls_eq_add {e : ℕ} (he : d ≤ e + 1) {P : Fin e → LB X}
    (hP : ∀ i, (P i).IsLB) (hM : M.IsLB) (hA : A.IsLB) (hB : B.IsLB)
    (hc : cls M hM = cls A hA + cls B hB) :
    interNum k F (Fin.cons M P : Fin (e + 1) → LB X) =
      interNum k F (Fin.cons A P : Fin (e + 1) → LB X) +
        interNum k F (Fin.cons B P : Fin (e + 1) → LB X) := by sorry
