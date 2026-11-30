-- Prove2me | Theorems.hex_2b.hex_a2.Thm_GlobalTheory_StrictHensOfHens_map_maximalIdeal_lift
-- name    : GlobalTheory.StrictHensOfHens.map_maximalIdeal_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:02:05.483561+00:00
-- url     : https://prove2.me/theorems/2ba294bf-ee72-51ba-8ad1-18d8bec08c7b
-- title:
--   Strict Hens Of Hens: map maximal Ideal lift
-- statement:
--   The Strict Hens Of Hens construction uses the map maximal Ideal lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneTmulOfSurjective.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOneTmulOfSurjective.lean#L157-L159

import Mathlib
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_e5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveBaseChangeResidueFieldOfFiniteEtale
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOneTmulOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.StrictHensOfHens
open Polynomial
variable {R : Type} [CommRing R] [HenselianLocalRing R] {Ω : Type} [Field Ω]
  [Algebra (ResidueField R) Ω] [IsSepClosure (ResidueField R) Ω]

theorem GlobalTheory.StrictHensOfHens.map_maximalIdeal_lift (E : Idx R Ω) :
    (maximalIdeal R).map (algebraMap R (Lift R Ω E)) = maximalIdeal (Lift R Ω E) := by sorry
