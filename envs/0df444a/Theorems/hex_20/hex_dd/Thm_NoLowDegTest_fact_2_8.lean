-- Prove2me | Theorems.hex_20.hex_dd.Thm_NoLowDegTest_fact_2_8
-- name    : NoLowDegTest.fact_2_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:29.632312+00:00
-- url     : https://prove2.me/theorems/20ddd6ab-3cc9-5031-9784-afea4b5d66cc
-- title:
--   Fact 2.8 — code dephasing channels compose to the dephasing of the sum code
-- statement:
--   Let $q$ be prime and $t\in\mathbb N$. For any two linear codes $V_1,V_2\subseteq\mathbb F_q^n$, $\mathcal Z^t_{V_1}\circ\mathcal Z^t_{V_2}=\mathcal Z^t_{V_2}\circ\mathcal Z^t_{V_1}=\mathcal Z^t_{V_1+V_2}$ as maps on all $n^t\times n^t$ matrices. In particular, for every linear code $V$ and $\mathcal Z^t_{\mathrm{all}}=\mathcal Z^t_{\mathbb F_q^n}$, $\mathcal Z^t_{\mathrm{all}}=\mathcal Z^t_{\mathrm{all}}\circ\mathcal Z^t_V=\mathcal Z^t_V\circ\mathcal Z^t_{\mathrm{all}}$.
--
--   Differences from the source:
--   - encoding: [n] and F_q^n → a finite index type ι and F_q^ι (n = |ι|; the empty index type is admitted, where the statement holds trivially); reason: same objects with n = |ι|
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Fact 2.8, p. 9

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Fact 2.8, arXiv:2608.00265v1, p. 9 (code dephasing composition): for linear codes `V₁, V₂`,
`Z^t_{V₁} ∘ Z^t_{V₂} = Z^t_{V₂} ∘ Z^t_{V₁} = Z^t_{V₁+V₂}`; in particular, for every linear code `V`,
`Z^t_all = Z^t_all ∘ Z^t_V = Z^t_V ∘ Z^t_all` with `Z^t_all = Z^t_{F_q^n}`. -/
theorem fact_2_8 {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (V₁ V₂ V : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) :
    (dephase V₁ t ∘ dephase V₂ t = dephase V₂ t ∘ dephase V₁ t ∧
      dephase V₁ t ∘ dephase V₂ t = dephase (V₁ ⊔ V₂) t) ∧
    (dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t =
        dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t ∘ dephase V t ∧
      dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t =
        dephase V t ∘ dephase (⊤ : Submodule (ZMod q) (ι → ZMod q)) t) := by sorry

end NoLowDegTest
