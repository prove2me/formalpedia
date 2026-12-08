-- Prove2me | Theorems.hex_11.hex_15.Thm_TCS500_Atlas_TCS0154
-- name    : TCS500.Atlas.TCS0154
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:26.267941+00:00
-- url     : https://prove2.me/theorems/11150914-02a2-51cc-9bea-ce2f6b344453
-- title:
--   Separating words problem (TCS-0154)
-- statement:
--   Does there exist a universal constant $C>0$ such that any two distinct binary words of length $n\ge1$ can be distinguished by a deterministic finite automaton with at most $C\log_2(n+1)$ states? Distinguishing means accepting exactly one of the two words, with unrestricted behavior on all other words. The automaton may depend on the pair, and its complete one-pass transition model is defined below.
--
--   The parameter $n$ is a positive integer and both words have exactly $n$ symbols. A deterministic finite automaton (DFA) consists of a finite nonempty set $Q$, one initial state $q_0$, a total transition function $\delta:Q\times\{0,1\}\to Q$, and an accepting set $F\subseteq Q$. It reads its word once from left to right, starting at $q_0$, applies $\delta$ for each symbol and accepts exactly when its final state lies in $F$. There are no epsilon transitions, auxiliary storage or external position counters. All states, including any rejecting sink, count toward size. The automaton may depend on the pair of words, and either orientation of acceptance is allowed. Its behavior on other words is unrestricted. The minimum is finite, since a DFA can recognize a singleton word, and the maximum is over a finite nonempty set of pairs. No efficiency requirement is imposed on finding the automaton.
--
--   Precisely, write
--
--
--   $$
--
--   s(n)=\max_{\substack{u,v\in\{0,1\}^n\\u\ne v}}
--   \min\bigl\{|Q|:\text{a DFA with state set }Q\text{ accepts exactly one of }u,v\bigr\}.
--
--   $$
--
--
--   The maximum and minimum use the model above. A complete DFA recognizing one fixed length-$n$ word has at most $n+2$ states, so $1\le s(n)\le n+2$.
--
--   The assertion $s(n)=O(\log n)$ is expressed for all positive lengths using $\log_2(n+1)$. One universal constant must cover every length and every pair of distinct words; no efficiency bound is imposed on constructing the separating automaton.
--
--   Prove in Lean that one constant $C$ works for every pair of distinct equal-length binary words. To refute the bound, show that for every $C>0$ some pair requires more than $C\log_2(n+1)$ states.
-- source:
--   TCS-0154, Separating words problem, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-0154. Wojciech Czerwiński Automata Exchange, 19.4 https://automata.exchange/19.04-separating-words-problem/. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean (AtlasA.TCS0154).

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

theorem TCS500.Atlas.TCS0154 :
    AtlasA.TCS0154 := by sorry
