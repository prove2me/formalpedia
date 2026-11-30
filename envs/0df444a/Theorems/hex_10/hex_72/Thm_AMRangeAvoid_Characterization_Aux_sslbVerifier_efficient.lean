-- Prove2me | Theorems.hex_10.hex_72.Thm_AMRangeAvoid_Characterization_Aux_sslbVerifier_efficient
-- name    : AMRangeAvoid.Characterization.Aux.sslbVerifier_efficient
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:10.367464+00:00
-- url     : https://prove2.me/theorems/10728615-091d-4255-bfa1-47812609a225
-- title:
--   The SSLB verifier of Theorem 3.3 runs in polynomial time
-- statement:
--   The predicate of the shifted-hash verifier $V_{\mathrm{SSLB}}$ from the proof of Theorem 3.3 is computable in deterministic polynomial time.
--
--   On input a self-delimiting encoding of a triple $(x,r,w)$ of binary strings, the verifier checks the prescribed message lengths $|r|=|w|=4\cdot 10^6(|x|+1)^{12}$, decodes $x$ as an SSLB instance $(n,\tau,P,C)$, rejects if $4\tau>2^n$, computes the parameters $d=12n$, $N=dn$, $k=2d-1+\lfloor\log_2\tau^d\rfloor$, $R=k(N+1)$, $\ell=R+1$, $t=\ell R+2$, $h=\lceil\log_2\ell\rceil$, and for each of the $t$ challenge blocks checks the selected shift index, the $k$ linear equations $A's=b'$ over $\mathbb F_2$ and the $d$ membership witnesses by evaluating the circuit $P$. All of this is polynomial in the length of the encoded triple.
--
--   **Formalization Note** Efficiency means `PolyTime sslbVerifier.program`: an actual Mathlib `TM2` machine with a polynomial clock computes the one-bit answer on the framed triple encoding.
-- source:
--   Zeyong Li, Derandomizing (Fragments of) Arthur–Merlin with Range Avoidance, STOC 2027 submission #502, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/502.pdf, Theorem 3.3, printed pp.15–16 (PDF pp.17–18): efficiency of Arthur's check

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol

namespace AMRangeAvoid.Characterization.Aux

theorem sslbVerifier_efficient : sslbVerifier.efficient := by sorry

end AMRangeAvoid.Characterization.Aux
