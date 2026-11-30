-- Prove2me | Theorems.hex_41.hex_c9.Thm_PositivityTheory_Rg_DzCount_finite_cuspidal_of_isCuspidal
-- name    : PositivityTheory.Rg.DzCount.finite_cuspidal_of_isCuspidal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:33:34.214256+00:00
-- url     : https://prove2.me/theorems/41c9485a-de2b-55b6-8dbe-41b3ffc0e5fc
-- title:
--   Dz Count: finite cuspidal of is Cuspidal
-- statement:
--   The Dz Count construction uses the finite cuspidal of is Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/FiniteCuspidalOfIsCuspidal.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/FiniteCuspidalOfIsCuspidal.lean#L88-L99

import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_7d.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsIrreducibleTransportRep
import Definitions.hex_84.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCuspidalWithLabelStatement
import Definitions.hex_f6.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalLabelUniqueStatement
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_5c.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_FiniteCuspidalOfIsCuspidal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount

theorem PositivityTheory.Rg.DzCount.finite_cuspidal_of_isCuspidal {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (τ : FDRep ℂ (GL (Fin n) K)) (h : Formalism.IrreducibleCountingLemmas.TYPES.IsCuspidal K τ) : FinCusp τ.ρ := by sorry
