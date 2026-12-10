-- Prove2me | Theorems.hex_38.hex_bb.Thm_GRHReadable_New_evalGL_labelChar_mul_det
-- name    : GRHReadable.New.evalGL_labelChar_mul_det
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T00:18:04.235205+00:00
-- url     : https://prove2.me/theorems/38bb6665-bbf7-5701-b67a-400b23be0834
-- title:
--   GRHReadable.New.evalGL_labelChar_mul_det: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finite.GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.Nat.GRHReadable.New.Hall.GRHReadable.New`, with `open GRHReadable`, `open _root_.Polynomial _root_.GRHReadable.New.Hall _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Function`):
--
--   ```lean
--   lemma evalGL_labelChar_mul_det [Algebra k K]
--       [DecidableEq n] (hc : IsLabel r c) (χ : MulChar k ℂ) (g : GL n k) :
--       (labelChar T c).evalGL g * χ g.val.det =
--         (labelChar T (c.scaleRoots (charName T χ))).evalGL g
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Hall` and `GRHReadable.New.IsLabel` (definitions bundle `GRHReadableT016` of this split); `GRHReadable.New.instCommRingHall` and `GRHReadable.New.labelChar` (definitions bundle `GRHReadableT025` of this split); `GRHReadable.New.Hall.evalGL` (definitions bundle `GRHReadableT027` of this split); `GRHReadable.New.IsFaithfulMulChar` (definitions bundle `GRHReadableT031` of this split); `GRHReadable.New.charName` (definitions bundle `GRHReadableT043` of this split).
--
--   **Used by.** The proofs of `GRHReadable.New.Selmer.IsFormOfType.isRepOfType_normalisedRep`, `GRHReadable.New.Selmer.exists_isMainSummand_descentPair` and `GRHReadable.New.Selmer.normalisedRep_quadratic_on_inertia` of this split import it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_43.hex_98.Def_GRHReadableT043

section

attribute [-instance] _root_.GRHReadable.New.Cohomology.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHReadable.New.Lift.instAlgebraWittFqAinf _root_.GRHReadable.New.Lift.instFinitePadicIntWittFq _root_.GRHReadable.New.Parameters.instSMulΦFinPlaceE _root_.GRHReadable.New.QuadField.instNeZeroNat _root_.GRHReadable.New.Variety.ThetaNull.instFiniteSubtypeMvPolynomialMemSubmoduleHomogeneousSubmodule_solutions _root_.GRHReadable.New.Variety.ThetaNull.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHReadable.New.Variety.addCommGroupH _root_.GRHReadable.New.Variety.instAlgebraSubtypeMemSubring_solutions _root_.GRHReadable.New.Variety.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHReadable.New.instDistribMulActionGForall𝔸 _root_.GRHReadable.New.instFactPrimeValNat_solutions _root_.GRHReadable.New.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instIsAddHaarMeasureProdVolume_solutions _root_.GRHReadable.New.instIsAlgebraicRingOfIntegers_solutions _root_.GRHReadable.New.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHReadable.New.instNumberFieldAdjoinRoot_solutions _root_.GRHReadable.New.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHReadable.New.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHReadable.instNormedSpaceComplexSubtypeMemSubmodule_solutions
namespace GRHReadable.Finite end GRHReadable.Finite
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.Nat end GRHReadable.Nat
namespace GRHReadable.New.Hall end GRHReadable.New.Hall
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New

section LabelTwist

open _root_.Polynomial _root_.GRHReadable.New.Hall _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Finite _root_.Finite _root_.GRHReadable.Nat _root_.Nat _root_.Finset.Nat _root_.Function

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Fintype n]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : k[X]} (a : kˣ)

lemma evalGL_labelChar_mul_det [Algebra k K]
    [DecidableEq n] (hc : IsLabel r c) (χ : MulChar k ℂ) (g : GL n k) :
    (labelChar T c).evalGL g * χ g.val.det =
      (labelChar T (c.scaleRoots (charName T χ))).evalGL g := by
  sorry

end LabelTwist

end New
end GRHReadable
end
