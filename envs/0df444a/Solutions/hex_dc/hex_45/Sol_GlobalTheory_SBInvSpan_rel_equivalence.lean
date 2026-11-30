-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.rel_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:41.4203+00:00
-- url     : https://prove2.me/submissions/4b52a5e8-937b-45da-abb5-8f8d734948e9

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_25.hex_d3.Thm_GlobalTheory_SBInvSpan_rel_refl
import Theorems.hex_de.hex_2d.Thm_GlobalTheory_SBInvSpan_rel_trans
import Theorems.hex_42.hex_eb.Thm_GlobalTheory_SBInvSpan_rel_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p : Type} [Fintype m] [DecidableEq m]
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {t c : k} (hv : valuation k t < 1) : Equivalence (Rel (m := m) (p := p) t c) :=
  ⟨rel_refl t c, rel_symm hv, rel_trans ((Valuation.mem_integer_iff _ _).2 hv.le)⟩
end GlobalTheory.SBInvSpan
