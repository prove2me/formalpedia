-- Prove2me | Theorems.hex_47.hex_fb.Thm_P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_pT_succ__32c515c74d6a
-- name    : P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_pT_succ__32c515c74d6a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:33.867794+00:00
-- url     : https://prove2.me/theorems/47fbf5be-5faa-54ac-8325-28733c1e5118
-- title:
--   P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks p T succ  32c515c74d6a: P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks p T succ  32c515c74d6a
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks p T succ  32c515c74d6a construction uses the P2 M Positivity Theory Adelic Quotient Data Transform Embedding Blocks p T succ  32c515c74d6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TransformEmbeddingBlocks.lean#L19-L25

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_e6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquiv
import Definitions.hex_45.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TransformEmbeddingBlocks
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.TransformEmbeddingBlocks
variable {E : Type} [Field E] [NumberField E]

theorem P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_pT_succ__32c515c74d6a (ψ : AddChar (Ad E) ℂ) {a : ℕ} (j d : ℕ) (f : GA E a → ℂ) :
    pT ψ j (d + 1) f = colT ψ j (pT ψ (j + 1) d f) := by sorry

alias «PositivityTheory».«AdelicQuotientData».«TransformEmbeddingBlocks».«pT_succ'» := P2M_PositivityTheory_AdelicQuotientData_TransformEmbeddingBlocks_pT_succ__32c515c74d6a
