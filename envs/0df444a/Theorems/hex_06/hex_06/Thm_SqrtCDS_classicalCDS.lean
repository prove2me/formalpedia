-- Prove2me | Theorems.hex_06.hex_06.Thm_SqrtCDS_classicalCDS
-- name    : SqrtCDS.classicalCDS
-- status  : Proved
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:20:44.748093+00:00
-- url     : https://prove2.me/theorems/06061821-1188-5363-a54f-abd1078a0552
-- title:
--   Classical disclosure for binary inner product requires $\Omega(\sqrt n)$ bits of communication and shared entropy
-- statement:
--   Alice and Bob receive $n$-bit strings $x,y$ respectively. Both may know the secret bit. They share a finite random variable $R$ independent of the inputs and secret. Each sends one message to a referee, in alphabets $A,B$ respectively. Each sender uses the local input, the secret, the shared variable and independent private randomness. The referee knows both inputs and receives only the messages.
--
--   For every pair with binary inner product one, a common randomized decoder must recover either bit with error at most $1/10$. For every pair with inner product zero, a single distribution on the pair of messages must be within total variation distance $1/10$ of the transcript law for each bit. The decoder and simulator may depend on the input pair.
--
--   There are absolute constants $c>0$ and $n_0$ such that for every $n\ge n_0$ both costs satisfy
--
--   $$
--   \log_2|A|+\log_2|B|\ge c\sqrt n,\qquad H(R)\ge c\sqrt n,
--   $$
--
--   where $H$ denotes Shannon entropy in bits.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/Proofs.lean#L72-L74

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model

theorem SqrtCDS.classicalCDS : ExplicitCDS.ClassicalLowerBound := by sorry
