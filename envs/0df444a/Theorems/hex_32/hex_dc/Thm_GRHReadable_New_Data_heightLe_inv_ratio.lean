-- Prove2me | Theorems.hex_32.hex_dc.Thm_GRHReadable_New_Data_heightLe_inv_ratio
-- name    : GRHReadable.New.Data.heightLe_inv_ratio
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:14:54.505694+00:00
-- url     : https://prove2.me/theorems/32dc6970-a644-5cc1-94d8-8615a41542d0
-- title:
--   GRHReadable.New.Data.heightLe_inv_ratio: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.AutChar.GRHReadable.New.Data.CriticalPair.GRHReadable.New.Exchange.GRHReadable.New.LValueData.GRHReadable.New.Rows.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar`):
--
--   ```lean
--   theorem heightLe_inv_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
--       (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
--       HeightLe (6 * D.denominatorBudget - D.directionAmount) fun ι : PrimePadicIso ↦
--         (p.ratio ((θ ι).powTwist j))⁻¹
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.PrimePadicIso` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.HeightLe` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Data` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.CriticalPair`, `GRHReadable.New.Data.LiftIndex` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.MFoldTwist`, `GRHReadable.New.Data.CriticalPair.IsMainPair` and `GRHReadable.New.Data.CriticalPair.ratio` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.directionAmount` (definitions bundle `GRHReadableT162` of this split); `GRHReadable.New.Data.MFoldTwist.powTwist` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.denominatorBudget` (definitions bundle `GRHReadableT170` of this split); `GRHReadable.New.Data.IsRegularFamily` (definitions bundle `GRHReadableT178` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.heightLe_liftDeterminant_ratio` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_bb.hex_7d.Def_GRHReadableT178

section

attribute [-instance] _root_.GRHReadable.New.Data.instHasLogLowerHPowRealNatOfNatϱHMulLogB _root_.GRHReadable.New.Data.instIsAdmissibleEFilling _root_.GRHReadable.New.Data.instNeZeroNatB _root_.GRHReadable.New.Data.instNonemptyY _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Data.unitarySignFrameY _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexLatticeMiddle _root_.GRHReadable.New.Filling.instIsHermitianUnitMiddleIndexRatMiddle _root_.GRHReadable.New.Grading.instIsClosedGInfCoeSubgroupBesselReal _root_.GRHReadable.New.Grading.isFiniteMeasure_besselMeasure _root_.GRHReadable.New.Grading.isMulRightInvariant_haar_besselGroup _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues _root_.GRHReadable.New.Space.instCountableGeneralLinearGroup _root_.GRHReadable.instTraceOne𝔸f
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.AutChar end GRHReadable.New.AutChar
namespace GRHReadable.New.Data.CriticalPair end GRHReadable.New.Data.CriticalPair
namespace GRHReadable.New.Exchange end GRHReadable.New.Exchange
namespace GRHReadable.New.LValueData end GRHReadable.New.LValueData
namespace GRHReadable.New.Rows end GRHReadable.New.Rows
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

noncomputable section

namespace New.Data

open _root_.GRHReadable.Matrix _root_.Matrix _root_.Fintype _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHReadable.New.Rows _root_.GRHReadable.New.LValueData _root_.Submodule _root_.GRHReadable.New.Data.CriticalPair _root_.GRHReadable.New.Exchange _root_.GRHReadable.New.AutChar

variable {P : Parameters} {D : Data P}

theorem heightLe_inv_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (6 * D.denominatorBudget - D.directionAmount) fun ι : PrimePadicIso ↦
      (p.ratio ((θ ι).powTwist j))⁻¹ := by
  sorry

end New.Data

end
end GRHReadable
end
