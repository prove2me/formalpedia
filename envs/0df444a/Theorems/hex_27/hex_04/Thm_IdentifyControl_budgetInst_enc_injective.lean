-- Prove2me | Theorems.hex_27.hex_04.Thm_IdentifyControl_budgetInst_enc_injective
-- name    : IdentifyControl.budgetInst_enc_injective
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:07:15.17079+00:00
-- url     : https://prove2.me/theorems/2704e267-9e84-5ae2-8d57-dcb1e95c33af
-- title:
--   Codes of instances $(G, s, t, k)$ are uniquely decodable
-- statement:
--   The code of an instance $(G, s, t, k)$ of the problem of Theorem 4.11 determines the instance: if two instances $I$ and $J$ have the same code, then $I = J$.
--
--   Here an instance consists of a digraph $G$ on the nodes $\{0, \dots, n-1\}$ with an ordered list of arcs (tail, head), two nodes $s, t$ and a budget $k \in \mathbb N$. Its code is the word over $\{0,1,2\}$ that lists, in this order, $n$, the number $m$ of arcs, the tail and head of every arc, $s$, $t$ and $k$, each number written in binary (least significant bit first) and followed by the separator $2$:
--
--   $$
--   \mathrm{enc}(G, s, t, k) = \langle n\rangle\,\langle m\rangle\,\langle a_1\rangle\langle b_1\rangle \cdots \langle a_m\rangle\langle b_m\rangle\,\langle s\rangle\,\langle t\rangle\,\langle k\rangle.
--   $$
--
--   Unique decodability is what makes the language of yes-instances well defined as a set of words: a word is a yes-word exactly when the instance it codes is a yes-instance. It is used in the reduction proving Theorem 4.11.
--
--   **Formalization Note** The code is `BudgetInst.enc` of the definition `IdentifyControl_Encoding`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Theorem 4.11, p. 15 (PDF 16); instance codes as fixed in the mission definition IdentifyControl_Encoding

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_84.hex_b5.Def_BudgetCoreExchange_Sigma2P
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_23.hex_27.Def_IdentifyControl_BundleGadget

set_option autoImplicit false

namespace IdentifyControl

theorem budgetInst_enc_injective : Function.Injective BudgetInst.enc := by sorry

end IdentifyControl
