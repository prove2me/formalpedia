-- Prove2me | Theorems.hex_00.hex_43.Thm_TCS500_Atlas_TCS0969
-- name    : TCS500.Atlas.TCS0969
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T18:02:37.891365+00:00
-- url     : https://prove2.me/theorems/004319b7-967a-5330-a3c8-a63616a28351
-- title:
--   Polylogarithmic space for one-pass approximation of LIS length (TCS-0969)
-- statement:
--   Does one uniform randomized one-pass streaming algorithm use $O((\log(n+2))^k)$ bits for some fixed $k$ and return a factor-two estimate of the longest strictly increasing subsequence on every fixed length-$n$ stream over $\{1,\ldots,n\}$? With $L(x)$ the true length, the final integer output must satisfy
--   $$
--   \Pr[L(x)/2\le\widehat L\le L(x)]\ge 2/3.
--   $$
--
--
--   ### Definitions and conventions
--
--   The stream length $n\ge1$ is known before the stream begins. The input contains exactly $n$ integers, each in the ordered alphabet $\{1,\ldots,n\}$, represented in binary. Repetitions are allowed: the input is an arbitrary sequence and need not be a permutation. The asymptotic parameter is the number of items $n$, whereas memory is measured in bits, not in stored items or machine words. An explicit input list occupies $O(n\log(n+2))$ bits.
--
--   An increasing subsequence retains selected positions in their original order; the positions need not be consecutive. Both inequalities in its definition are strict. In particular, repeated equal values cannot both appear in such a subsequence. The strictly decreasing sequence has LIS length one, while $(1,2,\ldots,n)$ has LIS length $n$. The problem asks only for the length estimate. It does not require the positions or values of a witnessing subsequence.
--
--   A single pass gives sequential access to the items from first to last, with no rewind, rereading, permutation of the stream or random-access queries to earlier positions. The algorithm may retain information about previous items only in its working memory. Its output appears after the whole sequence has been processed. It need not approximate the LIS of every prefix or issue intermediate answers.
--
--   For each fixed valid sequence, the probability is taken over independent fair random bits used by the algorithm. The entire input is fixed independently of those bits. The guarantee is required separately for every sequence, including sequences with short LIS; there is no promise that the LIS contains a constant fraction of the input. The algorithm may fail on at most one third of its random executions for a particular sequence. No distribution on input sequences is imposed.
--
--   The output convention is an underestimate within a factor two, as in the later paper's multiplicative approximation definition. On successful executions it lies in $[L(x)/2,L(x)]$. This is not the wider interval $[L(x)/2,2L(x)]$. The output can be an integer: rounding up a real output in the chosen interval preserves both bounds because $L(x)$ is an integer. No additive error is allowed.
--
--   Use one finite uniform streaming program at all lengths. Its persistent state and temporary working storage are measured in bits; stored input values, counters, indices, retained random choices and output preparation all count. There is no external scratch storage, reusable random tape containing uncharged information, advice string or oracle. The stream itself is read-only sequential input. Fresh random bits may be consumed during computation; information about past bits can be reused only if it was retained within the counted memory.
--
--   Space is the maximum number of working bits used at any time, over every valid input of length $n$ and every random execution, including executions whose final answer is inaccurate. Call this quantity $s_A(n)$ for algorithm $A$. It is not expected space. The algorithm must terminate after processing its input, but the target imposes no separate update-time or total-time bound. Unlimited local computation does not permit additional storage or another pass. Knowing $n$ does not provide the input's LIS length or any statistic of the sequence.
--
--   ### Answer criterion
--
--   Prove in Lean the existence of one uniform algorithm, one exponent and a worst-case polylogarithmic bit bound with this guarantee on every fixed input, or prove that no such algorithm exists. Space is bounded on every coin history.
-- source:
--   TCS-0969, Polylogarithmic space for one-pass approximation of LIS length. https://vaclavrozhon.github.io/atlas/#TCS-0969
--   Amit Chakrabarti Problem 44: Approximating LIS Length in the Streaming Model 2011 Bertinoro 2011; revision 655, last modified 7 March 2013. Factor-two randomized space question, mentioning one pass and constant passes separately. https://sublinear.info/index.php?title=Open_Problems:44
--   Parikshit Gopalan; T. S. Jayram; Robert Krauthgamer; Ravi Kumar Estimating the Sortedness of a Data Stream 2007 SODA 2007, pp. 318–327; §1.1 explains strict versus nondecreasing subsequences and §2 counts space in input symbols, with a log alphabet-size conversion to bits; Theorem 2.3. Publisher record: https://research.ibm.com/publications/estimating-the-sortedness-of-a-data-stream https://www.wisdom.weizmann.ac.il/~robi/papers/GJKK-stream-SODA07.pdf
--   Amit Chakrabarti A Note on Randomized Streaming Space Bounds for the Longest Increasing Subsequence Problem 2012 Information Processing Letters 112(7), 261–263, 31 March 2012; ECCC TR10-100 full version, §1 and Theorems 1.1 and 3.1. Full text: https://eccc.weizmann.ac.il/report/2010/100/download/ https://doi.org/10.1016/j.ipl.2011.12.008
--   Anna Gal; Gillat Kol; Raghuvansh R. Saxena; Huacheng Yu Optimal White-Box Adversarial Streaming Lower Bounds for Approximating LIS Length 2026 ITCS 2026, 64:1–64:17, published 23 January 2026; §1 defines strict LIS and the approximation interval, §1.1 Theorem 1 requires white-box adaptive inputs, factor 1.1 and alphabet size at least 3n. The ordinary randomized problem is explicitly left open in the introduction. https://doi.org/10.4230/LIPIcs.ITCS.2026.64
--   Naohito Matsumoto; Masashi Kiyomi Breaking the Square-Root Space Barrier for Longest Increasing Subsequence 2026 arXiv v1, November 24, 2026. Theorem 1 and §3 allow repeated access to the read-only input. https://arxiv.org/abs/2611.31831v1

import Definitions.hex_36.hex_96.Def_TCS500_Target_0969

theorem TCS500.Atlas.TCS0969 :
    AtlasA.Stream.polylogSpaceLIS := by sorry
