-- Prove2me | solution 1 for PositivityTheory.KCo.bx_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:17:46.051323+00:00
-- url     : https://prove2.me/submissions/773fdb3f-a146-4588-89de-8dfe7df6429e

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Theorems.hex_c5.hex_3a.Thm_PositivityTheory_KCo_bx_compact
import Theorems.hex_8d.hex_22.Thm_PositivityTheory_KCo_bx_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {S : Type} [Fintype S]
namespace PositivityTheory.KCo
theorem _root_.solution {c : k} (c' : k) (hc : c ≠ 0) : Finite (bx S c' ⧸ (bx S c).addSubgroupOf (bx S c')) :=
  have : CompactSpace (bx S c') := isCompact_iff_compactSpace.1 (bx_compact c')
  AddSubgroup.quotient_finite_of_isOpen _ ((bx_open hc).preimage continuous_subtype_val)
end PositivityTheory.KCo
