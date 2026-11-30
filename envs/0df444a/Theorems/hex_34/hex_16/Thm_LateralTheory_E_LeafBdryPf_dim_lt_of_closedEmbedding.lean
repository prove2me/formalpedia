-- Prove2me | Theorems.hex_34.hex_16.Thm_LateralTheory_E_LeafBdryPf_dim_lt_of_closedEmbedding
-- name    : LateralTheory.E.LeafBdryPf.dim_lt_of_closedEmbedding
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:21.853136+00:00
-- url     : https://prove2.me/theorems/34165193-3e36-5140-9916-920db929e47e
-- title:
--   Leaf Bdry Pf: dim lt of closed Embedding
-- statement:
--   The Leaf Bdry Pf construction uses the dim lt of closed Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean#L27-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafBdryPf.lean#L27-L61

import Definitions.hex_e8.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeoCut
import Definitions.hex_3e.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_LeafBdryPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Set Order TopologicalSpace Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafBdryPf

theorem LateralTheory.E.LeafBdryPf.dim_lt_of_closedEmbedding {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [IrreducibleSpace Y]
    (f : Z → Y) (hf : IsClosedEmbedding f) (hfin : topologicalKrullDim Y < ⊤) (hne : (range f)ᶜ.Nonempty) :
    topologicalKrullDim Z < topologicalKrullDim Y := by sorry
