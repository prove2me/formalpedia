-- Prove2me | Theorems.hex_32.hex_20.Thm_MetricSelfDualCompletion_Completion_Host_AG_card_fibre
-- name    : MetricSelfDualCompletion.Completion.Host.AG.card_fibre
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:38:32.612151+00:00
-- url     : https://prove2.me/theorems/32206d84-295e-5d49-ac3f-dd1deb649893
-- title:
--   Fibres over $x_0=\beta\notin\mathbb F_{16}$ have $16^h$ good points
-- statement:
--   Complete splitting of the fibres $x_0=\beta$, $\beta\notin\mathbb F_{16}$, in the second Garcia–Stichtenoth tower over $\mathbb F_{256}$ ($q=16$).
--
--   Let $h\ge0$ and let $\beta\in\mathbb F_{256}$ with $\beta^{16}+\beta\neq0$, i.e. $\beta\notin\mathbb F_{16}$. Then the number of good points $p=(p_0,\dots,p_h)$ with $p_0=\beta$ is
--   $$\#\{p\in\mathrm{Pt}(h):p_0=\beta\}=16^{h}.$$
--   Here a good point satisfies $p_0^{16}+p_0\neq0$ and $p_{i+1}^{16}+p_{i+1}=p_i^{16}/(p_i^{15}+1)$.
--
--   Since $[F_h:\mathbb F_{256}(x_0)]=16^h$, this says that every rational place $x_0=\beta$ with $\beta\notin\mathbb F_{16}$ splits completely in the tower. This is the geometric fact behind the length $n=240\cdot16^h$ of the explicit AG codes. It is also behind the fibre-trace identity $\sum_{P\mid\beta}\iota_P(z)=\mathrm{Tr}(z)(\beta+s)$ used in the orthogonality argument.
-- source:
--   Garcia–Stichtenoth, J. Number Theory 61 (1996) 248–273, second tower over F_{q^2} (q=16): complete splitting of x_0 = β, β ∉ F_q (Lemma 3.9)

import Mathlib
import Definitions.hex_dc.hex_12.Def_MetricSelfDualCompletion_Completion_Host_AGRows

namespace MetricSelfDualCompletion.Completion.Host.AG
open QEC.Coding
open Classical in
theorem card_fibre (h : ℕ) (β : F256) (hβ : β ^ 16 + β ≠ 0) :
    Fintype.card {P : Pt h // P.1 0 = β} = 16 ^ h := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
