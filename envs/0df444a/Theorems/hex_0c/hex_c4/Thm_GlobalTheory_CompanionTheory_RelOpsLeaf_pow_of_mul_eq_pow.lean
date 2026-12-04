-- Prove2me | Theorems.hex_0c.hex_c4.Thm_GlobalTheory_CompanionTheory_RelOpsLeaf_pow_of_mul_eq_pow
-- name    : GlobalTheory.CompanionTheory.RelOpsLeaf.pow_of_mul_eq_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:20:13.942507+00:00
-- url     : https://prove2.me/theorems/0cc40475-c55d-5408-9f57-9fb04a71b04d
-- title:
--   Rel Ops Leaf: pow of mul eq pow
-- statement:
--   The Rel Ops Leaf construction uses the pow of mul eq pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationOperations.lean#L62-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationOperations.lean#L62-L75

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_b5.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationOperations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct
open GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelOpsLeaf

theorem GlobalTheory.CompanionTheory.RelOpsLeaf.pow_of_mul_eq_pow {p q : ℂ[X]} {m n : ℕ} (hp : p.Monic) (hq : q.Monic)
    (hpd : p.natDegree = m) (hqd : q.natDegree = n) (h : p * q = (X - 1) ^ (m + n)) :
    p = (X - 1) ^ m ∧ q = (X - 1) ^ n := by sorry
