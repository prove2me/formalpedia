-- Prove2me | Theorems.hex_25.hex_ef.Thm_P06_MajorityBinaryProjections
-- name    : P06_MajorityBinaryProjections
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:15:17.662929+00:00
-- url     : https://prove2.me/theorems/25ef5156-f8d8-5b42-b1e0-cdb67f8042ca
-- title:
--   Boolean majority closure is equivalent to reconstruction from binary projections and to 2-CNF definability
-- statement:
--   For every finite coordinate type and every Boolean relation R on it, three conditions are equivalent: R is closed under coordinatewise majority of three rows; a row belongs to R exactly when R is nonempty and each of its one-coordinate and two-coordinate restrictions occurs in R; and R is definable on the same coordinates by a finite conjunction of clauses with at most two literals. Pair indices may coincide. For a decidable presentation, the canonical formula contains every such clause valid on R. Its models are exactly the projection-compatible rows even when R is not majority-closed, so it defines R exactly if and only if R is majority-closed. The empty clause handles the empty relation, including zero coordinates.
-- source:
--   Classical Boolean majority characterization of bijunctive relations. The reconstruction step formalizes the structural lemma in P06:v3:20261218T092545Z:01 by induction on the number of coordinates to be matched.

import Definitions.hex_c6.hex_31.Def_P06_MajorityBinaryModel

theorem P06_MajorityBinaryProjections : MajorityBinary.Statement := by sorry
