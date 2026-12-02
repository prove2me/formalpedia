-- Prove2me | Theorems.hex_02.hex_87.Thm_CapacityTwoLayers_six_clause_ternary_disjunction
-- name    : CapacityTwoLayers.six_clause_ternary_disjunction
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T14:46:55.135225+00:00
-- url     : https://prove2.me/theorems/0287d4bb-9f94-52b5-8b82-d84144f17c16
-- title:
--   Ternary disjunction as the projection of six adjacent-layer clauses with capacity two
-- statement:
--   Consider three consecutive layers of Boolean variables, $(x,y)$, $(a,b,c)$ and $(z)$. Each layer may have at most two true variables. For each pair $(r,s)$ in $\{(x,a),(y,b),(z,c)\}$ impose the two cross-layer clauses $(r\lor s)$ and $(\neg r\lor\neg s)$. Let $R$ be the projection onto $(x,y,z)$, allowing the middle layer to vary.
--
--   $$R(x,y,z)\quad\Longleftrightarrow\quad x\lor y\lor z.$$
--
--   In particular, the three unit vectors belong to $R$ but their coordinatewise majority does not. This is a finite obstruction to majority closure for capacity two, not a claim about infinite systems or computability.
-- source:
--   Self-contained three-layer construction, P02-C03: six displayed clauses and the three unit-vector witnesses.

import Mathlib.Data.Bool.Basic

theorem CapacityTwoLayers.six_clause_ternary_disjunction :
    let R := fun x y z : Bool => ∃ a b c : Bool,
      ((x || a) && (!x || !a) && (y || b) && (!y || !b) &&
       (z || c) && (!z || !c) && !(a && b && c)) = true
    let maj := fun i j k : Bool => (i && j) || (i && k) || (j && k)
    (∀ x y z, R x y z ↔ (x || y || z) = true) ∧
    R true false false ∧ R false true false ∧ R false false true ∧
    ¬ R (maj true false false) (maj false true false) (maj false false true) := by sorry
