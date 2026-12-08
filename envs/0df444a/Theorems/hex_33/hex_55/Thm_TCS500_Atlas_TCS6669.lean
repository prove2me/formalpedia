-- Prove2me | Theorems.hex_33.hex_55.Thm_TCS500_Atlas_TCS6669
-- name    : TCS500.Atlas.TCS6669
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:34.192319+00:00
-- url     : https://prove2.me/theorems/3355c103-f306-5c75-b3b0-a1b18ac4e657
-- title:
--   Breaking two for sum-of-pairs multiple sequence alignment (TCS-6669)
-- statement:
--   Does there exist a rational constant $\varepsilon\in(0,1)$ and a uniform deterministic polynomial-time algorithm that returns a $(2-\varepsilon)$-approximation for minimum sum-of-pairs alignment of any number of strings under an input metric substitution-and-gap cost?
--
--   An instance gives $k\ge2$ explicit strings over a finite alphabet $\Sigma$, and a table $d:(\Sigma\cup\{-\})^2\to\mathbb Q_{\ge0}$ encoded by binary numerators and denominators. The distinguished gap symbol $-$ is not an input-string symbol. Promise $d(a,b)=d(b,a)$, $d(a,b)=0$ exactly when $a=b$, and the triangle inequality for all alphabet and gap symbols. An alignment is a $k$-row array of equal-length strings over $\Sigma\cup\{-\}$ such that erasing gaps from each row returns its input string, and no column consists entirely of gaps. The cost is $\sum_{1\le i<j\le k}\sum_c d(A_{i,c},A_{j,c})$. The minimum is over all such alignments. Empty input strings are allowed, and the all-empty instance has the empty alignment and zero optimum. The output is an explicit feasible alignment with cost at most $(2-\varepsilon)$ times optimum. Time is measured on a deterministic finite-tape Turing machine in the total bit length of the explicit strings and metric table. The constant, finite program and polynomial are independent of $k$, the alphabet, lengths and costs. The metric promise is part of the input domain; the algorithm must halt within one fixed polynomial on all input strings, with output correctness required on well-formed promised instances. Ordinary length-delimited encodings list all alphabet symbols, all strings, and all metric-table entries; empty strings still have explicit list entries. If $N$ is the total number of input symbols, every feasible alignment has at most $N$ columns because each column contains at least one non-gap symbol. Hence the feasible set is finite and nonempty, and the stated minimum is attained. A zero optimum requires a zero-cost output. Gap costs are charged separately per column and pair; no additional gap-opening or run-length penalty is present.
--
--   Give a complete Lean-checked proof of one rational $0<\varepsilon<1$, one uniform deterministic algorithm and one polynomial bit-time bound that always return a feasible alignment of cost at most $(2-\varepsilon)\operatorname{OPT}$ for every promised instance, including zero-optimum cases. Alternatively prove in Lean that no such choices exist. The improvement and polynomial must be independent of the number of strings, alphabet, lengths and rational metric entries; a fixed-number-of-strings guarantee or a conditional lower bound alone does not decide the full proposition.
-- source:
--   TCS-6669, Breaking two for sum-of-pairs multiple sequence alignment, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6669. Tao Jiang; Paul Kearney; Ming Li Some Open Problems in Computational Molecular Biology, Multiple sequence alignment and approximation questions. https://profs.sci.univr.it/~rrizzi/classes/BioComp2003/homeworks/openProblems.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Strings.lean (TCS500.Full.D.alignment).

import Definitions.hex_68.hex_d0.Def_TCS500_D_Structures

theorem TCS500.Atlas.TCS6669 :
    TCS500.Full.D.alignment := by sorry
