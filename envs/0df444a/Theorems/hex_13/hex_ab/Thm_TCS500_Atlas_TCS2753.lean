-- Prove2me | Theorems.hex_13.hex_ab.Thm_TCS500_Atlas_TCS2753
-- name    : TCS500.Atlas.TCS2753
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:09.673427+00:00
-- url     : https://prove2.me/theorems/13ab9639-8f16-5aab-8a47-e36582d51cf0
-- title:
--   Fault-adaptive Byzantine agreement at optimal resilience (TCS-2753)
-- statement:
--   Does there exist a uniform deterministic synchronous protocol and an absolute constant $C>0$ such that, for every integer $t\ge0$, with $n=2t+1$ named processes and trusted ideal signature setup as defined below, the protocol solves binary strong Byzantine agreement against every adaptive adversary corrupting at most $t$ processes, and every execution with $f\le t$ actual corruptions has total communication at most
--
--
--   $$
--
--   C\,n(f+1)
--
--   $$
--
--
--   words sent by processes while they follow the protocol? The protocol receives $n,t$, identities and the setup, but not the eventual value of $f$. The bound includes communication after a process decides. No bound on the number of rounds is imposed beyond eventual decision by every never-corrupted process.
--
--   Processes have distinct identities $1,\ldots,n$, know the membership and threshold $t$, and each starts with one input bit. Every pair has a reliable authenticated channel. Time is divided into synchronous rounds known to all processes. A message sent by a noncorrupted process to another noncorrupted process is delivered by the end of that round. A send to each of several recipients is charged separately; there is no free broadcast primitive.
--
--   An adversary may choose which processes to corrupt as the execution develops, after observing communication, with at most $t$ distinct processes ever corrupted. Corruption is permanent and reveals the process’s state and signing capability. Corrupted processes may send inconsistent messages, omit messages, or stop. They cannot impersonate an uncorrupted sender or create signatures forbidden by the ideal signing interface. Honest messages already sent retain the stated reliable-delivery guarantee. Let $f$ be the total number of distinct processes corrupted during the execution. Correct processes for agreement, termination and validity are those never corrupted.
--
--   Each correct process must eventually decide one bit, once and irrevocably. Agreement requires that all such decisions are equal. Strong unanimity requires that, if every correct process’s original input is the same bit $b$, their decision is $b$, regardless of the inputs and messages of corrupted processes. With mixed correct inputs, either bit is permitted.
--
--   The trusted setup occurs before the measured execution and supplies public verification information and private signing capabilities. Ordinary signatures are publicly verifiable and can be produced only by the named signer; once produced, they may be copied and forwarded. For any publicly specified threshold $q\in\{1,\ldots,n\}$, an ideal threshold-signature instance permits each process to create a share on a specified message. Shares from at least $q$ distinct processes on that same message can be combined locally into one constant-size publicly verifiable certificate. A certificate can be created only from the required distinct shares, or copied if already available. Corrupted signers can provide their own shares on arbitrary messages. This idealization rules out forgery exactly; it does not assert unconditional security of a physical cryptographic implementation. Setup and local signature operations incur no communication charge beyond transmitting their inputs or outputs.
--
--   A word carries a constant number of input bits, ordinary signatures, signature shares or threshold certificates, together with $O(\log(n+2))$ ordinary control bits. These constants are fixed independently of $n,t,f$. An arbitrary list of signers, values or certificates is charged for all its contents; compression into one threshold certificate is allowed only through the stated interface. Every nonempty message costs at least one word. Local computation is unrestricted. A protocol is uniform if a single finite algorithm specifies each process’s behavior from its identity, input, parameters, setup and local history. It uses no random choices outside the ideal setup.
--
--   The communication measure counts every word sent while a process is uncorrupted, including words sent by a process that is later corrupted, and all permitted protocol traffic after decisions. Arbitrary traffic sent after corruption is excluded. The bound holds in every allowed execution, not merely in expectation or in the worst case $f=t$. The case $t=0,n=1$ is included.
--
--   Within a round, local steps, authenticated sends and corruptions may be interleaved. An honest send immediately commits its nonempty packet to delivery and a later corruption cannot withdraw it. When every still-honest process finishes the round, packets are delivered before the next round in an arbitrary order at each receiver. A fair schedule gives every process and round transition repeated opportunities to proceed. One transmitted atom is either a control word with O(log(n+2)) bits or an opaque signature, share or certificate; forwarding several atoms charges once per atom. Any fixed number packed into a word only changes the absolute communication constant.
--
--   A positive benchmark answer requires a complete Lean-checked protocol, correctness proof and uniform $C n(f+1)$ word bound in the specified ideal model. A negative answer would require a Lean-checked impossibility proof for this quantified assertion. The target is binary existence with an asymptotic resource guarantee, so no numerical $1/100$ tolerance applies. Published mathematics now gives the positive answer; this archived record does not claim that the protocol has already been formalized in Lean.
-- source:
--   TCS-2753, Fault-adaptive Byzantine agreement at optimal resilience, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-2753. Shir Cohen; Idit Keidar; Alexander Spiegelman Make Every Word Count: Adaptive Byzantine Agreement with Fewer Words, OPODIS 2022, pp. 18:1–18:21; §§2–3, Table 1, §7 and §8 conclusion https://doi.org/10.4230/LIPIcs.OPODIS.2022.18. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Byzantine.lean (AtlasA.Byzantine.TCS2753).

import Definitions.hex_bc.hex_91.Def_TCS500_A_Protocols

theorem TCS500.Atlas.TCS2753 :
    AtlasA.Byzantine.TCS2753 := by sorry
