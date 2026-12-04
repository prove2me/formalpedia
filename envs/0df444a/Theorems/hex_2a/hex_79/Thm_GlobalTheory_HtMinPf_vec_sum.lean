-- Prove2me | Theorems.hex_2a.hex_79.Thm_GlobalTheory_HtMinPf_vec_sum
-- name    : GlobalTheory.HtMinPf.vec_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:20:26.176921+00:00
-- url     : https://prove2.me/theorems/2a7992ce-aa68-5943-92ed-c31852936a78
-- title:
--   Ht Min Pf: vec sum
-- statement:
--   The Ht Min Pf construction uses the vec sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuantitativeMahlerCriterionUnitaryGroup.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuantitativeMahlerCriterionUnitaryGroup.lean#L33-L41

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_07.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CuspIntegralBasisCovolumeConstantStatement
import Definitions.hex_0e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsReducedBasisBoundedTypeOfInstanceStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralVectorBasesBoundedFiniteUnitaryClassesStatement
import Definitions.hex_08.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactIntegralUnitaryFinitePartStatement
import Definitions.hex_ea.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuantitativeMahlerCriterionUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
open GlobalTheory GlobalTheory.HtMinPf
variable (I : AutInst)

theorem GlobalTheory.HtMinPf.vec_sum (y : I.Ginf) {N : ℕ} (z : Fin N → ℤ) (e : Fin N → Fin I.n → I.E) :
    vec I y (∑ i, z i • e i) = ∑ i, ((z i : ℝ)) • vec I y (e i) := by sorry
