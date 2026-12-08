-- Prove2me | Theorems.hex_48.hex_12.Thm_TCS500_Atlas_TCS1020
-- name    : TCS500.Atlas.TCS1020
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:25.573878+00:00
-- url     : https://prove2.me/theorems/4812c4e5-f5a7-5be5-82f1-6ab9c2e1d097
-- title:
--   Polynomial-length constant-query locally decodable codes (TCS-1020)
-- statement:
--   Do there exist an integer $q\ge1$, real constants $C\ge1$, $d\ge1$ and $0<\delta<1/2$, such that for every integer message length $k\ge1$ there are an integer $n$ with $k\le n\le Ck^d$, an injective encoding
--
--
--   $$
--
--    E_k:\{0,1\}^k\longrightarrow\{0,1\}^n,
--
--   $$
--
--
--   and randomized local decoders $D_{k,i}$ for every $i\in\{1,\ldots,k\}$, satisfying
--
--
--   $$
--
--    \Pr[D_{k,i}^{\,z}=x_i]\ge\frac23
--
--   $$
--
--
--   for every message $x\in\{0,1\}^k$ and every received word $z\in\{0,1\}^n$ differing from $E_k(x)$ in fewer than $\delta n$ coordinates, while each decoder reads at most $q$ bits of $z$ on every execution?
--
--   Here $k$ counts message bits and $n$ counts stored codeword bits. The Hamming distance between two length-$n$ words is the number of coordinates where they differ. The allowed corruptions are precisely the words at Hamming distance strictly less than $\delta n$, as in the source definition. In particular the uncorrupted codeword is included. The constants $q,C,d,\delta$ are fixed before $k$; they do not depend on the message, requested coordinate, corruption or code length. The blocklength $n=n(k)$, encoding and decoder descriptions may depend on $k$. Polynomial blocklength does not require constant rate or a polynomial of any prescribed degree.
--
--   This is an existence question in the classical randomized bit-query model. For fixed $k,n,i,E_k$, a deterministic query procedure is a finite binary decision tree of depth at most $q$. Each internal node is labelled by a coordinate $j\in\{1,\ldots,n\}$; the oracle returns the single bit $z_j$, and this chooses the next child. Each leaf is labelled by the output bit zero or one. A randomized decoder is a probability distribution over such trees, fixed independently of $x$ and $z$. This describes adaptive queries: later coordinates may depend on earlier answers. Repeated queries count toward the same bound, and early stopping is allowed. The tree distribution may depend on the requested index and the code, but the only information it learns about the actual received word is through the queried bits.
--
--   The probability in the statement is solely over that decoder's private randomness. The guarantee holds separately for every triple $(x,z,i)$; a single random choice need not decode all message coordinates at once. Corruptions may depend on the full encoding and message and are computationally unrestricted, but $z$ is fixed before the decoder draws its randomness. There is no secret key or randomness shared with the channel. The output is one bit: an erasure symbol, a candidate list or success only averaged over requested indices does not meet the definition.
--
--   Encoding linearity, systematic form and local correction of every codeword coordinate are not required. There is no bound on encoding time, decoder computation between queries or description length, and no additional requirement that one efficient uniform program construct the family. The finite decision-tree formulation makes the query resource explicit without granting access to any unqueried received bits. Codes must be available for every message length under one set of constants; a finite catalogue or a query bound growing with $k$ does not suffice.
--
--   Give a complete Lean-checked proof of this existence statement, specifying or proving the existence of the encodings and decoders and verifying the common constants, polynomial blocklength, worst-case query bound and all corruption/success quantifiers; or give a complete Lean-checked proof of its logical negation.
--
--   An efficient explicit construction is sufficient but is not required. A negative proof must rule out every fixed query count and every polynomial degree, including nonlinear codes and the unrestricted decoder model. A lower bound only for two or three queries, only for matching-vector constructions, or only for locally correctable codes does not establish that negation. Relaxed, approximate, list or amortized decoding and growing-alphabet symbol queries require a proved conversion meeting the exact binary single-bit requirements. No approximation tolerance applies to the yes/no target.
-- source:
--   TCS-1020, Polynomial-length constant-query locally decodable codes, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-1020. Salil P. Vadhan Pseudorandomness, Definition 7.35 printed p. 241; Theorem 7.51 p. 251; Open Problem 7.53 printed p. 252 / PDF page 255 https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Codes.lean (TCS500.Full.D.localDecode).

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

theorem TCS500.Atlas.TCS1020 :
    TCS500.Full.D.localDecode := by sorry
