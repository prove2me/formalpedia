-- Prove2me | Theorems.hex_10.hex_35.Thm_CityYao_twopc_correct
-- name    : CityYao.twopc_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:15.317927+00:00
-- url     : https://prove2.me/theorems/10358cad-80ec-5453-8cbf-5f1d64d7d8b8
-- title:
--   Correctness of Yao's two-party protocol
-- statement:
--   In Yao's protocol in the OT-hybrid model, for a well-formed circuit $C$ on $n_1+n_2$ inputs, any $F$, inputs $x_1,x_2$ and all coins, both parties output $C(x_1\Vert x_2)$.
-- source:
--   Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175

import Mathlib
import Definitions.hex_79.hex_3f.Def_CityYao

namespace CityYao

/-- **Correctness of Yao's two-party protocol** (OT-hybrid model). For a well-formed circuit on
`n₁ + n₂` inputs, any PRF and all coins, both parties output `C(x₁ ‖ x₂)`. -/
theorem twopc_correct {n₁ n₂ G m κ : ℕ} (F : Key κ → Tw G → Lab κ)
    (C : Circuit (n₁ + n₂) G m) (hC : C.WF) (x₁ : Fin n₁ → Bool) (x₂ : Fin n₂ → Bool)
    (c : Coins (n₁ + n₂) G κ) :
    out₁ F C x₁ x₂ c = eval C (Fin.append x₁ x₂) ∧
      out₂ F C x₁ x₂ c = eval C (Fin.append x₁ x₂) := by sorry

end CityYao
