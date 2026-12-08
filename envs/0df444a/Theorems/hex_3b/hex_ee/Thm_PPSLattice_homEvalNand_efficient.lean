-- Prove2me | Theorems.hex_3b.hex_ee.Thm_PPSLattice_homEvalNand_efficient
-- name    : PPSLattice.homEvalNand_efficient
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T21:23:01.763205+00:00
-- url     : https://prove2.me/theorems/3bee1e53-ea3e-50e8-847c-31d18cdff6fd
-- title:
--   Polynomial-time machine realization of the NAND gadget evaluator
-- statement:
--   The image and witness algorithms of the straight-line lattice gadget evaluator have deterministic polynomial-time implementations in the platform's machine model. On the encoded tuple containing $q$ in binary, $n,m,\ell$ in unary, the input matrix, and the NAND circuit, the first machine produces the encoded image matrix. Given also the Boolean input $x$, the second machine produces the encoded witness matrix. Each machine is a single uniform implementation over all the encoded inputs specified by the efficiency predicate.
--
--   The algebraic correctness and the witness norm are accounted for by the separate correctness theorem. This target asks for the encoded machine realization and its running-time bound.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission (manuscript sha256 7f9c493f…), §3.1, Homomorphic Computation, properties (1)–(2), pp.16–17. Sentence introducing the two deterministic polynomial-time algorithms.

import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient

theorem PPSLattice.homEvalNand_efficient : PPSLattice.homEvalNand.Efficient := by sorry
