-- Prove2me | Theorems.hex_29.hex_15.Thm_GlobalTheory_CompanionTheory_RelOpsLeaf_charpoly_smul_eq_scaleRoots
-- name    : GlobalTheory.CompanionTheory.RelOpsLeaf.charpoly_smul_eq_scaleRoots
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:20:17.369368+00:00
-- url     : https://prove2.me/theorems/2915dca4-9796-5641-8291-887dc672d820
-- title:
--   Rel Ops Leaf: charpoly smul eq scale Roots
-- statement:
--   The Rel Ops Leaf construction uses the charpoly smul eq scale Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationOperations.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationOperations.lean#L32-L41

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
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

theorem GlobalTheory.CompanionTheory.RelOpsLeaf.charpoly_smul_eq_scaleRoots (f : Module.End ℂ V) {t : ℂ} (ht : t ≠ 0) :
    (t • f).charpoly = f.charpoly.scaleRoots t := by sorry
