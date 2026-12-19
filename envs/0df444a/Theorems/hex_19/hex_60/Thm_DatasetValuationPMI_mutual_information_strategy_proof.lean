-- Prove2me | Theorems.hex_19.hex_60.Thm_DatasetValuationPMI_mutual_information_strategy_proof
-- name    : DatasetValuationPMI.mutual_information_strategy_proof
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-18T16:58:46.115397+00:00
-- url     : https://prove2.me/theorems/19602e8b-b89e-58a2-aaae-4eaee027636b
-- title:
--   Proposition 4.1 (corrected: informative original dataset, I(D;T) ≠ 0)
-- statement:
--   In the Section 3 model, where the original dataset D and the test dataset T are conditionally independent given θ, restrict the curation-method domain to deterministic measurable curations f for which the Shannon mutual information I(f(D);T), defined as the KL divergence of the joint law from the product of the marginals, is computable. If I(D;T) is computable and nonzero, then this score is strategy-proof: every strategic method scores no higher than identity, and the score is nonconstant.
--   Differences from the source:
--   - correction: the source says the mutual-information score is strategy-proof whenever computable, including nonconstancy → Lean assumes I(D;T) ≠ 0; reason: when I(D;T) = 0 the data-processing inequality forces every curation to score 0, so Definition 3.6's nonconstant clause fails (DISPROOF.md); when I(D;T) ≠ 0 a constant curation scores 0, so the premise excludes exactly the laws on which the printed claim is false.
--   - encoding: the source writes an expected pointwise density ratio → Lean uses KL of the joint measure from the product of its marginals on the subtype where absolute continuity and integrability make that real KL computable; reason: this is the standard measure-theoretic encoding of the same Shannon mutual information and covers discrete and continuous datasets.
-- source:
--   arXiv:2405.18253v4, Proposition 4.1, p. 8

import Definitions.hex_96.hex_ea.Def_DatasetValuationPMI_Bayesian

open MeasureTheory ProbabilityTheory

namespace DatasetValuationPMI

/-- Proposition 4.1, corrected by the nondegeneracy premise `I(D;T) ≠ 0`: on laws with
`I(D;T) = 0` every curation method scores zero, so Definition 3.6's nonconstancy clause fails. -/
theorem mutual_information_strategy_proof
    {Ω Θ D T : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace D] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ : Ω → Θ) (data : Ω → D) (test : Ω → T)
    (hθ : Measurable θ) (hdata : Measurable data) (htest : Measurable test)
    (hconditional : IsMarkovChain μ data θ test hθ)
    (hidentity : ComputableMutualInformation μ data test hdata htest)
    (hinformative : mutualInformation μ data test hdata htest ≠ 0) :
    let C := {f : DataCurationMethod D //
      ComputableMutualInformation μ (fun ω => f (data ω)) test
        (f.measurable_toFun.comp hdata) htest}
    StrategyProof
      (fun f : C => StrategicCuration μ θ data hdata f.1)
      (fun f : C => mutualInformation μ (fun ω => f.1 (data ω)) test
        (f.1.measurable_toFun.comp hdata) htest)
      ⟨identityCuration D, by simpa [identityCuration] using hidentity⟩ := by sorry

end DatasetValuationPMI
