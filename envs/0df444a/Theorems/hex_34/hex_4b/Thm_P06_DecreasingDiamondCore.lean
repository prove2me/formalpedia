-- Prove2me | Theorems.hex_34.hex_4b.Thm_P06_DecreasingDiamondCore
-- name    : P06_DecreasingDiamondCore
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:32:06.926296+00:00
-- url     : https://prove2.me/theorems/344b4cb1-fdf1-5b87-809d-cff8cd203350
-- title:
--   Decreasing one-step diamonds give a unique normal form in each undirected component
-- statement:
--   Let R be a relation on any type and let a natural-valued weight strictly decrease along every R-step. Suppose that whenever x steps to y and z, either y = z or there is a p with one R-step from y to p and one from z to p. From every x there is a finite directed path to a unique core, meaning a state with no outgoing R-step. If x and y reduce to cores a and b respectively, then a = b if and only if a finite walk from x to y exists when each R-step may be traversed in either direction. Empty paths and walks are allowed.
-- source:
--   Combined abstract normal-form results from CleanDeletionCore and the P06 deletion normal uniqueness proof. Existence and uniqueness are included together with the walk criterion in a single statement.

import Definitions.hex_27.hex_f3.Def_P06_DecreasingDiamondCoreModel

theorem P06_DecreasingDiamondCore : P13CleanDeletion.Statement := by sorry
