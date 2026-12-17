-- Prove2me | Theorems.hex_17.hex_a9.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_HasNames_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:06.092325+00:00
-- url     : https://prove2.me/theorems/17a9d957-9109-5d85-b3bb-e641d9f86d11
-- title:
--   Unique local certificates for vertex names and weight sums
-- statement:
--   For all integers $M,B\ge0$, there are radius-one tests for naming vertices and summing weights on finite four-port maps. A connected map with a unique root and at most $M$ vertices admits a unique accepting labelling for each test, provided the vertex weights for the sum lie in $\{0,\ldots,B\}$.
--
--   $$
--   \begin{gathered}
--   |\Sigma_{\rm name}|\le(M+2)^{10},\qquad
--   |\Sigma_{\rm sum}|\le(M+B+2)^{10},\\
--   n:V\hookrightarrow\{0,\ldots,M-1\},\qquad
--   t(v)=\sum_{u\in V} w(u).
--   \end{gathered}
--   $$
--
--   The alphabets $\Sigma_{\rm name},\Sigma_{\rm sum}$ supply one label per vertex. With a unique root, acceptance of the naming test implies connectivity, the size bound and injectivity of the decoded names $n$. Acceptance of the sum test with a unique root gives the correct total $t(v)$ at every vertex for the supplied nonnegative weights $w$. An accepting naming on any nonempty map requires a root.
--
--   These certificates let local tests identify vertices and check global totals without specifying a numbering in the original input.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L94-L96 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames := by sorry
