-- Prove2me | Theorems.hex_2c.hex_fb.Thm_EfronBroadcast_Main_scale_progress
-- name    : EfronBroadcast.Main.scale_progress
-- status  : Open
-- author  : @mikedeng1
-- created : 2026-11-08T11:06:01.003941+00:00
-- url     : https://prove2.me/theorems/2cfb9d3c-e176-41e2-825b-9798f0b27089
-- title:
--   Claim 13 — scale progress dichotomy
-- statement:
--   Let $n=2^k$ and $t<n$. Consider one invocation of Ladder with public graphs $G_c$ as in Lemma 2, receiver $q$, target $M\le n$, inputs $A,P$ and senders with inputs $W_p$, where every correct sender holds at least $M$ values and a correct receiver's $P$ is a set whose correct members are senders. Let the adversary be $t$-bounded, with ideal signatures. Suppose $q$ is correct, and let scale $s\le k$, with $c=2^s$, start with $p$ senders and deficit $D=M-|A|$ and end with $p'$ senders and deficit $D'$. If $D'>0$, then
--   $$
--   4p'\le p\qquad\text{or}\qquad D'\le D-cp'.
--   $$
--   Since $A$ only grows, $D'>0$ means the scale completed all $R$ attempts.
--
--   Differences from the source:
--   - encoding: n a power of two; parties and value indices in [n]; attempts and virtual indices from 1 → n = 2^k with Fin (2^k); zero-based rounds, attempts and virtual indices; ⊥ as Option.none; reason: relabelling preserves every instance
--   - encoding: adversary controlling corrupt parties in a synchronous network, signatures that cannot be forged, a binding vector commitment → all corruption-time maps and message tables of NetAdversary subject to Unforgeable, and the commitment represented by the committed list itself and charged the commitment length; reason: a deterministic protocol has one run per adversary, so this covers every adaptive strategy; correct parties use the list only through opening verification
--   - reading: the pseudocode receives a request with opening π, without stating the check or a choice among several messages → the first request from q for this attempt whose opening has position below m naming the sender is taken, and all requests heard feed the check of line 21; reason: §3.1 describes the membership proof as an opening of the sender position in the list of the claimed length
--   - reading: request messages ⟨request, s, j, ρ, |P|, d⟩_q without an instance → the signed request also contains an instance tag; reason: the broadcast protocol runs many invocations, and a signature from one must not count in another
--   - generalization: RET over V = [n], with senders holding K ≥ M values → any instance tag, including cert = some b in which data values carry signatures, and a separate size at least M per sender; reason: cert = none is the source case, and a common K is a special case of per-sender sizes
-- source:
--   Yuval Efron, Jovan Komatovic, Ling Ren, Byzantine Broadcast in Õ(n²) Communication, STOC 2027 submission #526 (October 2026), p. 10, PDF p. 11, Claim 13; pinned local source.pdf, SHA256 626a479d5227c34ed2d6343fdc7113666962d88d8b482e8a2be02db9f8028a0f

import Mathlib
import Definitions.hex_5f.hex_64.Def_EfronBroadcast_Main_Ladder
set_option autoImplicit false

namespace EfronBroadcast.Main

/-- Claim 13, p. 10 (PDF p. 11). `S`, `S'` are the receiver's states at the start and the end of
scale `s`, with `c = 2^s`; the deficits are integers and `p' ≤ p/4` is `4 p' ≤ p`. -/
theorem scale_progress (k t : ℕ) (ht : t < 2 ^ k) (κ : ℕ) (I : LadderInstance (2 ^ k) k)
    (hG : ComparisonFamily κ k I.G) (adv : NetAdversary (2 ^ k) (LadderMsg (2 ^ k) k))
    (hadv : I.Admissible adv t) (hv : I.Valid adv.corruptions)
    (hq : IsCorrect adv.corruptions I.q) (s : ℕ) (hs : s ≤ k) :
    let S := ladderRecvState I adv (s * attemptsPerScale k * attemptLength k)
    let S' := ladderRecvState I adv ((s + 1) * attemptsPerScale k * attemptLength k)
    let D : ℤ := (I.M : ℤ) - S.A.card
    let D' : ℤ := (I.M : ℤ) - S'.A.card
    0 < D' → 4 * S'.P.length ≤ S.P.length ∨ D' ≤ D - 2 ^ s * S'.P.length := by sorry

end EfronBroadcast.Main
