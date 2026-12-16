-- Prove2me | Theorems.hex_35.hex_41.Thm_MayersQKD_accepted_information_continuity
-- name    : MayersQKD.accepted_information_continuity
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:21:58.063417+00:00
-- url     : https://prove2.me/theorems/35419d0e-46d0-51a5-b570-1cc2424a3314
-- title:
--   STRING-QOT — Information continuity for the unnormalized accepted law
-- statement:
--   For Mayers's STRING-QOT protocol, fix any attack and any prior $\mu$ on the $m$-bit string. Define the unnormalized accepted law $p(b,v)=2\Pr[\mathrm{Pass},C=1,B=b,V=v]$, its marginal $p_V(v)=\sum_b p(b,v)$, and
--   $$D=\sum_{b,v}|p(b,v)-\mu(b)p_V(v)|.$$
--   Prove the finite bound in bits
--   $$\Pr[\mathrm{Pass}]\, I(B;V\mid\mathrm{Pass},C=1)\le 8(m+1)\sqrt D.$$
--   The information is zero on a null conditioning event.
--
--   This is an auxiliary continuity estimate for the security criterion in §5. Summing the final measurement over its outcomes shows that passing is independent of the choice bit and the secret. Thus the accepted law has mass equal to the pass probability and retains the prior. For positive view weights compare the posterior entropy with that of the prior using the entropy continuity bound $h_2(t)+mt$ at total variation distance $t$. A square-root bound on binary entropy and weighted Cauchy–Schwarz give a bound independent of the view alphabet size.
-- source:
--   Derived auxiliary estimate for Mayers, Quantum Key Distribution and String Oblivious Transfer in Noisy Channels, https://arxiv.org/abs/quant-ph/9606003v1, §§5–6, security criterion and view law.

import Mathlib
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_11.hex_7b.Def_MayersQKD_Bits
import Definitions.hex_7f.hex_b7.Def_MayersQKD_Attack
import Definitions.hex_28.hex_5d.Def_MayersQKD_transcript
import Definitions.hex_b5.hex_02.Def_MayersQKD_testEffect

namespace MayersQKD

open Classical MayersBC in
theorem accepted_information_continuity (n r m : ℕ) (δ : ℝ)
    (A : Attack n r m) (prior : WildeQIT.FinDist (Bits m)) :
    let p := fun (b : Bits m) (v : View A) =>
      2 * mass (jointWeight A δ prior) (fun ω =>
        (runPass A δ ω.2.1 ω.2.2 ∧ ω.1 = true) ∧ ω.2.2.1 = b ∧ viewOf A δ ω = v)
    secrecyInfo A δ prior * passProb A δ prior ≤
      8 * ((m:ℝ) + 1) * Real.sqrt (∑ b, ∑ v, |p b v - prior.prob b * ∑ b', p b' v|) := by sorry

end MayersQKD
