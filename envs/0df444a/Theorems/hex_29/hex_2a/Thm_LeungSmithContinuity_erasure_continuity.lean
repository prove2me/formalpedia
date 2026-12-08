-- Prove2me | Theorems.hex_29.hex_2a.Thm_LeungSmithContinuity_erasure_continuity
-- name    : LeungSmithContinuity.erasure_continuity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:41.817214+00:00
-- url     : https://prove2.me/theorems/292a8780-f21f-5351-af0f-9097df6e19af
-- title:
--   Continuity of $Q_2(\mathcal E_p)$ and $Q_B(\mathcal E_p)$ in the erasure probability $p\in[0,1]$ (Sec. VI.B)
-- statement:
--   Let $\mathcal E_p$ be the qubit-to-qutrit erasure channel $\mathcal E_p(\rho)=(1-p)\rho+p|2\rangle\langle2|$, $p\in[0,1]$. Then $p\mapsto Q_2(\mathcal E_p)$ and $p\mapsto Q_B(\mathcal E_p)$ are continuous on $[0,1]$, where $Q_2$ and $Q_B$ are the operational quantum capacities with two-way and back classical assistance (Definitions 9 and 10).
--
--   Differences from the source:
--   - reading: $\mathcal E_p(\rho)=(1-p)\rho+p|2\rangle\langle2|$ on qubit states → $\mathcal E_p(X)=(1-p)X\oplus0+p\,\mathrm{Tr}(X)|2\rangle\langle2|$ on all qubit operators; reason: the linear extension of the printed formula, which is written for unit-trace states
--   - encoding: $\mathcal E_p$ for $p\in[0,1]$ → `erasureChannel p` with $p$ clamped to $[0,1]$; reason: the clamp is the identity on $[0,1]$, where continuity is asserted
--   - encoding: $n$-use protocol $A_0,M_{\to0},\mathcal N,B_1,M_{\leftarrow1},\dots,B_n,M_{\leftarrow n},A_n$ with arbitrary auxiliary systems → Kraus-form instruments over finite message alphabets and one finite Kraus index type, fixed finite memories starting in basis states, Bob\'s final decoding channel, $A_n$ omitted; reason: every protocol of the paper has this form (initial states and memory growth are realized by the first operations, $A_n$ acts only on Alice\'s discarded system), so the achievable rates are the same
--   - encoding: channels are linear trace-preserving completely positive maps → Kraus representations `WildeQIT.QChannel`; reason: Choi–Kraus theorem: the same set of maps
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Continuity of Q2(Ep) and QB(Ep) in p (Sec. VI.B), pp. 10-11

import Mathlib
import Definitions.hex_80.hex_21.Def_LeungSmithContinuity_Protocols
import Definitions.hex_f6.hex_84.Def_LeungSmithContinuity_Erasure

namespace LeungSmithContinuity

/-- **Continuity of `Q₂(E_p)` and `Q_B(E_p)` in `p`** (arXiv:0810.4931v2, Sec. VI.B, pp. 10-11). For
the qubit erasure channel `E_p(ρ) = (1 − p)ρ + p|2⟩⟨2|` (qubit to qutrit), `p ↦ Q₂(E_p)` and
`p ↦ Q_B(E_p)` are continuous on `[0, 1]`.

Formalization note: `E_p` is extended linearly, `E_p(X) = (1 − p)X ⊕ 0 + p Tr(X)|2⟩⟨2|`; `Q₂`, `Q_B`
are the operational capacities of Definitions 9 and 10. -/
theorem erasure_continuity :
    ContinuousOn (fun p : ℝ => twoWayCapacity (erasureChannel p)) (Set.Icc 0 1) ∧
    ContinuousOn (fun p : ℝ => backCapacity (erasureChannel p)) (Set.Icc 0 1) := by sorry

end LeungSmithContinuity
