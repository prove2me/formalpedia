-- Prove2me | Theorems.hex_39.hex_91.Thm_GRHReadable_New_exists_isRegularFamily
-- name    : GRHReadable.New.exists_isRegularFamily
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:56.035453+00:00
-- url     : https://prove2.me/theorems/39916d79-d8a7-586a-b971-c2f0b388421b
-- title:
--   GRHReadable.New.exists_isRegularFamily: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.GRHReadable.New.Data.GRHReadable.New.GaloisRep.GRHReadable.New.Selmer.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real`):
--
--   ```lean
--   lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
--       ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.PrimePadicIso` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.Data` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.MFoldTwist` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.IsRegularFamily` (definitions bundle `GRHReadableT178` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.exists_hasSmallRatios_heightLe_liftDeterminant_div` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_bb.hex_7d.Def_GRHReadableT178

section

attribute [-instance] _root_.GRHReadable.New.Data.isSplitLevel_nonInducedPlaces _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real

lemma New.exists_isRegularFamily {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.IsRegularFamily θ := by
  sorry
end GRHReadable
end
