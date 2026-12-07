-- Prove2me | Theorems.hex_2e.hex_ca.Thm_P2M_GlobalTheory_T_exists_hasNonzeroSec_pow_of_ample_sub_ample__7ec0a70b0165
-- name    : P2M_GlobalTheory_T_exists_hasNonzeroSec_pow_of_ample_sub_ample__7ec0a70b0165
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:09.50955+00:00
-- url     : https://prove2.me/theorems/2ecaaf88-b44e-56f4-a630-cac31a4bb6e8
-- title:
--   P2 M Global Theory T exists has Nonzero Sec pow of ample sub ample  7ec0a70b0165: P2 M Global Theory T exists has Nonzero Sec pow of ample sub ample  7ec0a70b0165
-- statement:
--   The P2 M Global Theory T exists has Nonzero Sec pow of ample sub ample  7ec0a70b0165 construction uses the P2 M Global Theory T exists has Nonzero Sec pow of ample sub ample  7ec0a70b0165 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasNonzeroSecPowOfAmpleSubAmpleStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasNonzeroSecPowOfAmpleSubAmpleStatement.lean#L17-L18

import Mathlib
import Definitions.hex_6e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasNonzeroSecPowOfAmpleSubAmple
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_38.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubschemeSubset
import Definitions.hex_0e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensOfForallIsPsEff
import Definitions.hex_cd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowLeGlobalSectionsDimLineBundlePow
import Definitions.hex_7b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasNonzeroSecPowOfAmpleSubAmpleStatement
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter Asymptotics
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Twist
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_hasNonzeroSec_pow_of_ample_sub_ample__7ec0a70b0165 : ∀ (k : Type) [Field k] [Infinite k] (X : Scheme.{0}) [IsIntegral X] [Algebra k Γ(X, ⊤)], IsProjOver (strHom k X) → ∀ d : ℕ, topologicalKrullDim X ≤ (d + 1 : ℕ) → ∀ (L B M : LB X) (hL : IsAmpleLB L) (hB : IsAmpleLB B) (hM : M.IsLB), cls L hL.isLB = cls M hM + cls B hB.isLB → ((d : ℤ) + 1) * interNum k (GlobalTheory.structureModule X) (Fin.cons B (fun _ : Fin d => L) : Fin (d + 1) → LB X) < topSelfIntersection k L (d + 1) → ∃ r, 1 ≤ r ∧ HasNonzeroSec (lbPow M r) := by sorry

alias «GlobalTheory».«T».«exists_hasNonzeroSec_pow_of_ample_sub_ample'» := P2M_GlobalTheory_T_exists_hasNonzeroSec_pow_of_ample_sub_ample__7ec0a70b0165
