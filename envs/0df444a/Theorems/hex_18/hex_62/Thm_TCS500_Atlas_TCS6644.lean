-- Prove2me | Theorems.hex_18.hex_62.Thm_TCS500_Atlas_TCS6644
-- name    : TCS500.Atlas.TCS6644
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:29.341652+00:00
-- url     : https://prove2.me/theorems/1862a1b2-cbe8-5ebd-9639-e1251e8bceca
-- title:
--   Decidability of termination for one-rule string rewriting (TCS-6644)
-- statement:
--   Is global termination of a one-rule string rewriting system decidable? The input is a finite alphabet $\Sigma$ and two explicitly written words $\ell,r\in\Sigma^{*}$. Define $u\to v$ when $u=x\ell y$ and $v=xry$ for some $x,y\in\Sigma^{*}$. Decide whether there exists no infinite sequence $w_0\to w_1\to w_2\to\cdots$ of finite words. The quantifier includes every starting word and every choice of replacement position.
--
--   The alphabet is a finite nonempty set listed by distinct binary symbol indices. Both sides of the rule are explicit finite sequences of these symbols, including possibly the empty word $\varepsilon$. No variables, compressed word descriptions, contexts supplied as inputs, or additional rewrite rules occur.
--
--   One rewrite step chooses one contiguous occurrence of $\ell$ and replaces it with $r$, preserving the prefix $x$ and suffix $y$. If $\ell=\varepsilon$, any boundary in a word, including its ends, is an occurrence. A rule application counts as a step even when the resulting word is identical to the original word. Thus $\ell=r$ admits a constant infinite reduction sequence from $\ell$.
--
--   Global termination means that for every $w_0\in\Sigma^{*}$ there is no function $w:\mathbb{N}\to\Sigma^{*}$ with first value $w_0$ and $w_i\to w_{i+1}$ for all $i\geq0$. There is no fixed leftmost or rightmost evaluation strategy. Requiring only that each word has some terminating sequence would be a different property.
--
--   Decidability asks for a single deterministic Turing machine that halts on every valid finite description and outputs yes exactly for globally terminating systems. No running-time bound is imposed. Malformed descriptions can be rejected. The rule itself varies across instances; neither its length nor the alphabet size is a fixed constant.
--
--   A complete Lean-checked proof of a total decision algorithm for all one-rule systems in this model, or a Lean-checked proof that no such algorithm exists. Deciding termination from one supplied start word, analyzing one strategy, or handling a restricted family of rules alone is insufficient.
-- source:
--   TCS-6644, Decidability of termination for one-rule string rewriting, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6644. Alfons Geser Decidability of Termination of Grid String Rewriting Rules, SIAM Journal on Computing 31(4), 1156–1168; abstract and grid-rule scope https://doi.org/10.1137/S009753979833297X. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS6644).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS6644 :
    AtlasA.TCS6644 := by sorry
