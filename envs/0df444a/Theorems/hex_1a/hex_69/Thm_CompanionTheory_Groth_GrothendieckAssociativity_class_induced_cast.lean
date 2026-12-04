-- Prove2me | Theorems.hex_1a.hex_69.Thm_CompanionTheory_Groth_GrothendieckAssociativity_class_induced_cast
-- name    : CompanionTheory.Groth.GrothendieckAssociativity.class_induced_cast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:04:21.669876+00:00
-- url     : https://prove2.me/theorems/1a69e76d-364f-5c99-aee0-8d1996287c78
-- title:
--   Grothendieck Associativity: class induced cast
-- statement:
--   The Grothendieck Associativity construction uses the class induced cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/MulClassBasisRight.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/GrothendieckRingPolynomial/MulClassBasisRight.lean#L27-L31

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MultiProdCompCongr
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeftStatement
import Definitions.hex_7f.hex_29.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MulClassBasisRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.ProdReorder
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open CompanionTheory.Groth.GrothendieckAssociativity

theorem CompanionTheory.Groth.GrothendieckAssociativity.class_induced_cast {r t N : ℕ} (h : r + t = N) {W : Type} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GL (Fin r) k × GL (Fin t) k) W) :
    cl0 (ind₂ (stdSum h) ρ) = cl0 (ind₂ (stdSum (rfl : r + t = r + t)) ρ) := by sorry
