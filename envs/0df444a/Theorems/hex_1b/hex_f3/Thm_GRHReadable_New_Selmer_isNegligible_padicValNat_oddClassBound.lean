-- Prove2me | Theorems.hex_1b.hex_f3.Thm_GRHReadable_New_Selmer_isNegligible_padicValNat_oddClassBound
-- name    : GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:16:25.807668+00:00
-- url     : https://prove2.me/theorems/1bf3fd52-97a7-5631-b195-5e378413f687
-- title:
--   GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.New.GRHReadable.New.Data.GRHReadable.New.GaloisRep.GRHReadable.New.Selmer.GRHReadable.Polynomial.GRHReadable`, with `open GRHReadable`, `open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real`):
--
--   ```lean
--   lemma New.Selmer.isNegligible_padicValNat_oddClassBound {P : Parameters} (D : Data P) :
--       D.IsNegligible 2000 fun l : ℕ ↦ padicValNat l (oddClassBound D)
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.Data` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.IsNegligible` (definitions bundle `GRHReadableT161` of this split); `GRHReadable.New.Selmer.oddClassBound` (definitions bundle `GRHReadableT185` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Selmer.isNegligible_denominatorError` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185

section

attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real

lemma New.Selmer.isNegligible_padicValNat_oddClassBound {P : Parameters} (D : Data P) :
    D.IsNegligible 2000 fun l : ℕ ↦ padicValNat l (oddClassBound D) := by
  sorry
end GRHReadable
end
