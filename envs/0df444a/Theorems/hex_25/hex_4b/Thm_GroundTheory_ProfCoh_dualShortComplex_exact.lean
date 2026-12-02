-- Prove2me | Theorems.hex_25.hex_4b.Thm_GroundTheory_ProfCoh_dualShortComplex_exact
-- name    : GroundTheory.ProfCoh.dualShortComplex_exact
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:14.315154+00:00
-- url     : https://prove2.me/theorems/254b733c-de46-5e67-bcd2-e6246600bd0b
-- title:
--   Prof Coh: dual Short Complex exact
-- statement:
--   The Prof Coh construction uses the dual Short Complex exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L124-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L124-L147

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
attribute [local instance 3000] Submodule.Quotient.module
variable (D : Rep.{u} (ULift.{u} ℤ) G)
variable {D}

theorem GroundTheory.ProfCoh.dualShortComplex_exact {S : ShortComplex (Rep.{u} (ULift.{u} ℤ) G)}
    (hS : S.ShortExact) : (dualShortComplex D S).Exact := by sorry
