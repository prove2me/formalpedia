-- Prove2me | Theorems.hex_22.hex_b4.Thm_GlobalTheory_Mem_TorsionRam_inv_natCast_mem
-- name    : GlobalTheory.Mem.TorsionRam.inv_natCast_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:44:17.380001+00:00
-- url     : https://prove2.me/theorems/22b4f132-cfe6-5676-8956-10788be5b20b
-- title:
--   Torsion Ram: inv nat Cast mem
-- statement:
--   The Torsion Ram construction uses the inv nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L219-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvdDiscrTorsionField.lean#L219-L223

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]

theorem GlobalTheory.Mem.TorsionRam.inv_natCast_mem (w : HeightOneSpectrum (𝓞 M)) {n : ℕ} (hn : (n : 𝓞 M) ∉ w.asIdeal) :
    (n : M)⁻¹ ∈ (w.valuation M).valuationSubring := by sorry
