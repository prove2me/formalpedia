-- Prove2me | Theorems.hex_07.hex_2b.Thm_GlobalTheory_DiffVanish_interNum_update_of_cls_eq_sum
-- name    : GlobalTheory.DiffVanish.interNum_update_of_cls_eq_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:09:09.068658+00:00
-- url     : https://prove2.me/theorems/072b0032-083a-584d-9deb-2674bc18eb6b
-- title:
--   Diff Vanish: inter Num update of cls eq sum
-- statement:
--   The Diff Vanish construction uses the inter Num update of cls eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L242-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsLinearMapMultilinearMapBaseChange.lean#L242-L253

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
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
variable [DecidableEq ι] (hd : d ≤ Fintype.card ι) (hL : ∀ i, (L i).IsLB) (i : ι)
include hd hL

theorem GlobalTheory.DiffVanish.interNum_update_of_cls_eq_sum {κ : Type*} (s : Finset κ) {P : κ → LB X}
    (hP : ∀ j, (P j).IsLB) (n : κ → ℤ) (hM : M.IsLB)
    (e : cls M hM = ∑ j ∈ s, n j • cls (P j) (hP j)) :
    interNum k F (Function.update L i M) =
      ∑ j ∈ s, n j * interNum k F (Function.update L i (P j)) := by sorry
