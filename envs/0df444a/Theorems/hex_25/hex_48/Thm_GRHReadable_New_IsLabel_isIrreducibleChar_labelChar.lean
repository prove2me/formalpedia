-- Prove2me | Theorems.hex_25.hex_48.Thm_GRHReadable_New_IsLabel_isIrreducibleChar_labelChar
-- name    : GRHReadable.New.IsLabel.isIrreducibleChar_labelChar
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:14:03.811534+00:00
-- url     : https://prove2.me/theorems/2548d97e-49d8-5a5d-8c59-59b0019f3bd2
-- title:
--   GRHReadable.New.IsLabel.isIrreducibleChar_labelChar: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.New.Hall.GRHReadable.New`, with `open GRHReadable`, `open _root_.Polynomial _root_.GRHReadable.New.Hall`):
--
--   ```lean
--   lemma IsLabel.isIrreducibleChar_labelChar (hc : IsLabel (Fintype.card n) c) :
--       IsIrreducibleChar ((labelChar T c).evalGL (n := n))
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall` and `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.instCommRingHall` and `GRHReadable.New.labelChar` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.Hall.evalGL` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsFaithfulMulChar` and `GRHReadable.New.IsIrreducibleChar` (definitions bundle `GRHReadableT031` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Data.IsComparisonOperator.norm_map_det_liftCompression_le`, `GRHReadable.New.Data.exists_normDet_goodLift_sq_eq`, `GRHReadable.New.Data.exists_span_isAuxiliaryForm_eq_top`, `GRHReadable.New.Data.isCentralProj_goodIdempotentAbove`, `GRHReadable.New.Data.isSpread_goodPoincare`, `GRHReadable.New.Data.primeRemainder_le`, `GRHReadable.New.Data.range_tupleIdem_le`, `GRHReadable.New.Data.span_short_integralRamified_eq_top`, `GRHReadable.New.Data.targetDim_eq_finrank_goodForms_spaceW`, `GRHReadable.New.GaloisRep.Attached.isLabelledAt`, `GRHReadable.New.Rows.hyperplaneSum_apply_eq_zero`, `GRHReadable.New.Rows.isOrthogonalToFalseLifts_glue_periodLift`, `GRHReadable.New.Selmer.IsFormOfType.isRepOfType_normalisedRep`, `GRHReadable.New.Selmer.denominatorLe_clearingBound`, `GRHReadable.New.Selmer.exists_isMainSummand_descentPair`, `GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia`, `GRHReadable.New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`, `GRHReadable.New.isCuspidalAt_convIndicator_tupleIdem` and `GRHReadable.New.shintani_lift_labelChar` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_50.hex_95.Def_GRHReadableT025
import Definitions.hex_24.hex_3e.Def_GRHReadableT027
import Definitions.hex_34.hex_37.Def_GRHReadableT031

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

section LabelCharacters

open _root_.Polynomial _root_.GRHReadable.New.Hall

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

lemma IsLabel.isIrreducibleChar_labelChar (hc : IsLabel (Fintype.card n) c) :
    IsIrreducibleChar ((labelChar T c).evalGL (n := n)) := by
  sorry

end LabelCharacters

end New
end GRHReadable
end
