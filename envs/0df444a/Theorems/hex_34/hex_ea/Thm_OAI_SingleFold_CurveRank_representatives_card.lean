-- Prove2me | Theorems.hex_34.hex_ea.Thm_OAI_SingleFold_CurveRank_representatives_card
-- name    : OAI.SingleFold.CurveRank.representatives_card
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:58:49.783228+00:00
-- url     : https://prove2.me/theorems/34ea164d-6c8e-4e90-9f9e-6b037b1df9cb
-- title:
--   At most eight representatives of $E(\mathbb{Q})/2E(\mathbb{Q})$
-- statement:
--   Let $E$ be $y^2=x^3-25x$, $T_0=(0,0)$, $T_5=(5,0)$ and $G=(25/4,75/8)$. The set of representatives
--   $$
--   \{O,T_0,T_5,T_0+T_5\}\ \cup\ \{O,T_0,T_5,T_0+T_5\}+G
--   $$
--   has at most $8$ elements.
--
--   Since these points cover $E(\mathbb{Q})$ modulo $2E(\mathbb{Q})$, the quotient has order at most $8$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/FiniteGeneration.lean#L78-L90

import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration

open OAI OAI.SingleFold OAI.SingleFold.CurveRank
open Descent

theorem OAI.SingleFold.CurveRank.representatives_card : representatives.card ≤ 8 := by sorry
