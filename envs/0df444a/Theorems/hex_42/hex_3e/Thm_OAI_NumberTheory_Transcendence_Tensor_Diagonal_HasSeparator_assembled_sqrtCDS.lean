-- Prove2me | Theorems.hex_42.hex_3e.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_HasSeparator_assembled_sqrtCDS
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled_sqrtCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:06.157483+00:00
-- url     : https://prove2.me/theorems/423e34ae-071b-5692-af69-6a3950fb6238
-- title:
--   Unique local certificates for partitions with few crossing ports
-- statement:
--   For every integer $a\ge0$, there are integers $K>0$ and $e\ge0$ independent of $M$ such that a radius-one test gives a unique accepting labelling on every finite four-port map with distinct names in $\{0,\ldots,M-1\}$. The labels partition the map into connected blocks of size at most $K$, each identified by the name of a leader in that block.
--
--   $$
--   \begin{gathered}
--   |\Sigma|\le(M+2)^e,\qquad
--   a\,|\{d:p(d)\ne p(\operatorname{flip}d)\}|
--   \le |V|+Kk .
--   \end{gathered}
--   $$
--
--   The first bound controls the label alphabet $\Sigma$. The second counts ports $d$ whose vertex and paired vertex have different block labels $p$. It holds for every $k$ satisfying the sparsity hypothesis. The sparsity hypothesis with parameter $k$ means that after contracting connected blocks, any $j$ blocks span at most $200(j+k)$ distinct directed arcs between different blocks.
--
--   The certified partition bounds the number of messages that have to pass between blocks in a local expansion.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean#L111-L113 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assembled_sqrtCDS :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator := by sorry
