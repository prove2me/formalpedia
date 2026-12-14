-- Prove2me | Theorems.hex_01.hex_b4.Thm_SimpleOmega94_formalOmega_square_eq_matMulExp
-- name    : SimpleOmega94.formalOmega_square_eq_matMulExp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T06:25:29.256636+00:00
-- url     : https://prove2.me/theorems/01b4f4c5-3ef6-52b5-bbeb-ec49628e52bd
-- title:
--   Equivalence of formal arithmetic exponent and tensor-rank exponent for square matrix multiplication
-- statement:
--   Let $F$ be an arbitrary field (of any characteristic and cardinality). Write $\omega_{\mathrm{arith}}(F; 1, 1, 1)$ for the formal division-free straight-line arithmetic exponent of square matrix multiplication (charging $1$ per addition, subtraction, and multiplication gate, with formal polynomial identity in the multivariate polynomial ring over $F$), and write $\omega_{\mathrm{rank}}(F) := \inf_{n \ge 2} \frac{\log R_F(\langle n, n, n \rangle)}{\log n}$ for the standard tensor-rank matrix multiplication exponent over $F$. Then
--
--   $$
--   \omega_{\mathrm{arith}}(F; 1, 1, 1) = \omega_{\mathrm{rank}}(F).
--   $$
--
--   This equivalence transfers any upper or lower bound between the division-free formal straight-line arithmetic model and the classical bilinear tensor-rank model over every field $F$.
-- source:
--   Strassen 1973 (Vermeidung von Divisionen) & Bürgisser–Clausen–Shokrollahi, Algebraic Complexity Theory, Ch. 15; OAI comparator MatrixExponent.lean

import Definitions.hex_07.hex_5d.Def_OAI_SpectralBooks_MatrixExponent
import Definitions.hex_f6.hex_7f.Def_mme_omega

set_option autoImplicit false

universe u

namespace SimpleOmega94

theorem formalOmega_square_eq_matMulExp (F : Type u) [Field F] :
    OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 1 = MME.matMulExp F := by
  sorry

end SimpleOmega94
