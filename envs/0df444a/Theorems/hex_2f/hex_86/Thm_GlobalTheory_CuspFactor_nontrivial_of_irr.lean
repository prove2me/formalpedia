-- Prove2me | Theorems.hex_2f.hex_86.Thm_GlobalTheory_CuspFactor_nontrivial_of_irr
-- name    : GlobalTheory.CuspFactor.nontrivial_of_irr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:35:01.360942+00:00
-- url     : https://prove2.me/theorems/2f86689e-73f6-4c4b-9edd-e871e7a614bc
-- title:
--   Cusp Factor: nontrivial of irr
-- statement:
--   The Cusp Factor construction uses the nontrivial of irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrrParIffCuspidalProduct.lean#L16-L19

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspFactor
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.IndefiniteRowSideFullHecke Representation
variable {G V W W' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CuspFactor.nontrivial_of_irr (τ : Representation ℂ G V) (h : τ.IsIrreducible) : Nontrivial V := by sorry
