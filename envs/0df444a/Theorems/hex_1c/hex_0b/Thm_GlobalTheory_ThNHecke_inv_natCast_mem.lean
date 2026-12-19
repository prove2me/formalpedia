-- Prove2me | Theorems.hex_1c.hex_0b.Thm_GlobalTheory_ThNHecke_inv_natCast_mem
-- name    : GlobalTheory.ThNHecke.inv_natCast_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:12:05.774258+00:00
-- url     : https://prove2.me/theorems/1c0bc8d6-7d16-50aa-ae33-c36a98888430
-- title:
--   Th NHecke: inv nat Cast mem
-- statement:
--   The Th NHecke construction uses the inv nat Cast mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFunctionalModPrimePowCommutesHeckeDiamond.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspFunctionalModPrimePowCommutesHeckeDiamond.lean#L21-L39

import Mathlib
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_20.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsThBActSgDDiamIff
import Definitions.hex_a0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOperatorHeckeTQEqUAddVTwistStatement
import Definitions.hex_8f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOperatorUpperULCommuteScaleOneStatement
import Definitions.hex_ed.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeDiamondActionStatement
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerClassEqImpPowRatio
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerRootOfInvariantTInvariant
import Definitions.hex_10.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogDerivQExpansionMulPrimePowCongr
import Definitions.hex_5c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFunctionalModPrimePowCommutesHeckeDiamond
import Theorems.hex_e6.hex_e3.Thm_Formalism_L2_SG_LocVolKap_inv_natCast_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.ThNHecke
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.ThNHecke.inv_natCast_mem (A : ValuationSubring Ω) {l q : ℕ} (hq : q.Prime) (hl : l.Prime) (hql : q ≠ l)
    (hlA : (l : Ω) ∈ A.nonunits) : ((q : Ω))⁻¹ ∈ A := by sorry
