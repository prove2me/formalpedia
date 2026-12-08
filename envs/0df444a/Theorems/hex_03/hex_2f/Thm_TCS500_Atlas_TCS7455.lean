-- Prove2me | Theorems.hex_03.hex_2f.Thm_TCS500_Atlas_TCS7455
-- name    : TCS500.Atlas.TCS7455
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:34.397483+00:00
-- url     : https://prove2.me/theorems/032fccea-7e7a-5452-8ac2-a22c07f2c90e
-- title:
--   Verifiable random functions from one-way functions alone (TCS-7455)
-- statement:
--   Does the existence of arbitrary one-way functions imply a standard-model verifiable random function on all $\lambda$-bit inputs with perfect correctness on honest evaluations, adaptive pseudorandomness and perfect uniqueness even for malformed public keys?
--
--   The security parameter $\lambda$ is supplied in unary. Honest algorithms are uniform probabilistic polynomial-time machines. Security quantifies over nonuniform polynomial-size probabilistic circuits with polynomially many oracle queries. All message, instance and witness lengths in the experiment are polynomial in $\lambda$. Use the [negligible-function convention](https://vaclavrozhon.github.io/atlas/definitions.html#crypto). The model supplies no random oracle, trusted hardware or additional computational assumption.
--
--   Assume a uniform polynomial-time family $f_\lambda:\{0,1\}^\lambda\to\{0,1\}^{\ell(\lambda)}$ with polynomially bounded output length. For uniform $X\in\{0,1\}^\lambda$, every admissible adversary given $\lambda$ and $f_\lambda(X)$ has negligible probability of returning any $\lambda$-bit $x'$ with $f_\lambda(x')=f_\lambda(X)$. Collisions are allowed.
--
--   $\operatorname{KeyGen}(1^\lambda)$ returns a public key pk and secret key sk. Deterministic Eval(sk,x) returns a $\lambda$-bit value for each x in $\{0,1\}^\lambda$, and Prove(sk,x) returns a proof. Deterministic Verify(pk,x,y,pi) accepts or rejects. For every security parameter $\lambda\ge1$, every pair $(pk,sk)$ that honest key generation can output, every $x\in\{0,1\}^\lambda$, and every proof $\pi$ that the honest prover can output on $(sk,x)$, require
--
--   $$
--   \operatorname{Verify}(pk,x,\operatorname{Eval}(sk,x),\pi)=1.
--   $$
--
--    This is the perfect provability condition in Definition 1 of Dodis and Yampolskiy. All sizes and runtimes are polynomial in $\lambda$.
--
--   Perfect uniqueness requires that for every public-key string of the permitted polynomial length, every x, and any two pairs (y,pi),(y-prime,pi-prime) accepted by Verify, y=y-prime. A malformed key may reject everything. There is no requirement that the proof string itself be unique.
--
--   For pseudorandomness, an adversary receives an honest pk and adaptively queries an oracle returning (Eval(sk,x),Prove(sk,x)). It chooses a fresh challenge x-star not previously queried, receives either Eval(sk,x-star) or an independent uniform $\lambda$-bit string, and continues oracle queries excluding x-star. No proof for the challenge is supplied. Its distinguishing advantage must be negligible. The domain has $2^\lambda$ inputs; weak security on randomly selected inputs is insufficient. Non-black-box techniques are allowed, and there is no setup beyond the individual generated key pair.
--
--   Give a complete Lean-checked construction with proofs of perfect honest correctness, perfect uniqueness and adaptive pseudorandomness from arbitrary one-way functions, or refute the unrestricted implication. A black-box separation alone does not rule out constructions using the one-way-function description.
-- source:
--   TCS-7455, Verifiable random functions from one-way functions alone, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7455. Yevgeniy Dodis; Aleksandr Yampolskiy A Verifiable Random Function with Short Proofs and Keys, Section 2.1, Definition 1, especially provability for every honest evaluation, and the assumptions of the construction. https://doi.org/10.1007/978-3-540-30580-4_28. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ProtocolExtensions.lean (Atlas500.B.ProtocolExtensions.tcs7455).

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

theorem TCS500.Atlas.TCS7455 :
    Atlas500.B.ProtocolExtensions.tcs7455 := by sorry
