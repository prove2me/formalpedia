-- Prove2me | Theorems.hex_0d.hex_dc.Thm_GlobalTheory_SupMeas_mem_sup_exists_mul
-- name    : GlobalTheory.SupMeas.mem_sup_exists_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:16.522072+00:00
-- url     : https://prove2.me/theorems/0ddc3dde-ce88-5198-b2d9-67a3a4162323
-- title:
--   Sup Meas: mem sup exists mul
-- statement:
--   The Sup Meas construction uses the mem sup exists mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureConjugationInvariant.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientMeasureConjugationInvariant.lean#L13-L27

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_e6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectQuotientMeasureConjugationInvariantStatement
import Definitions.hex_24.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugationMeasurePreservingSemidirectStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectMeasureRestrictionNormalPartStatement
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountableTransversalMeasureExtensionStatement
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScalingStatement
import Definitions.hex_9d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureConjugationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.SupMeas

theorem GlobalTheory.SupMeas.mem_sup_exists_mul {G : Type} [Group G] (N Q : Subgroup G) (hQ : ∀ q ∈ Q, ∀ n ∈ N, q * n * q⁻¹ ∈ N) :
    ∀ h ∈ Q ⊔ N, ∃ n ∈ N, ∃ q ∈ Q, n * q = h := by sorry
