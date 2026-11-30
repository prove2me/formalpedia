-- Prove2me | Theorems.hex_14.hex_2c.Thm_P2M_GlobalTheory_EigenGenerator_natCast_mem_primeOf__7d38c151fe5e
-- name    : P2M_GlobalTheory_EigenGenerator_natCast_mem_primeOf__7d38c151fe5e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:10.469252+00:00
-- url     : https://prove2.me/theorems/142cbf77-6d3a-5474-99f5-3d6a0dc22a47
-- title:
--   P2 M Global Theory Eigen Generator nat Cast mem prime Of  7d38c151fe5e: P2 M Global Theory Eigen Generator nat Cast mem prime Of  7d38c151fe5e
-- statement:
--   The P2 M Global Theory Eigen Generator nat Cast mem prime Of  7d38c151fe5e construction uses the P2 M Global Theory Eigen Generator nat Cast mem prime Of  7d38c151fe5e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPadicEmbeddingLeOneOfMemInverseHalfDifferent.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormPadicEmbeddingLeOneOfMemInverseHalfDifferent.lean#L58-L60

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.InertCompare Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.EigenGenerator

theorem P2M_GlobalTheory_EigenGenerator_natCast_mem_primeOf__7d38c151fe5e {E : Type} [Field E] {l : ℕ} [hl : Fact l.Prime] (ρ : E →+* ℂ_[l]) : (l : 𝓞 E) ∈ primeOf ρ := by sorry

alias «GlobalTheory».«EigenGenerator».«natCast_mem_primeOf'» := P2M_GlobalTheory_EigenGenerator_natCast_mem_primeOf__7d38c151fe5e
