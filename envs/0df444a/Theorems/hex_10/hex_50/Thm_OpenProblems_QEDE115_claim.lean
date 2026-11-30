-- Prove2me | Theorems.hex_10.hex_50.Thm_OpenProblems_QEDE115_claim
-- name    : OpenProblems.QEDE115.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:52:53.478844+00:00
-- url     : https://prove2.me/theorems/10501235-015f-4c0b-8a0d-a8d713b98724
-- title:
--   Rotor-router discs: logarithmic outer error
-- statement:
--   Rotor-router aggregation on $\mathbb Z^2$: rotors $\rho:\mathbb Z^2\to\{E,N,W,S\}$ start identically $E$; chips are added one at a time at $0$; a chip at an occupied site advances that site's rotor one step counterclockwise ($E\to N\to W\to S\to E$) and moves one lattice step in the new direction, stopping at the first unoccupied site it reaches. Let $A_n$ be the set of occupied sites after $n$ chips and $r=\sqrt{n/\pi}$. Prove that there is a constant $C$ with $A_n\subseteq\{z\in\mathbb Z^2:\|z\|_2\le r+C\log(2+r)\}$ for all $n\ge1$. (Levine-Peres prove $\{z:\|z\|_2\le r-C\log(2+r)\}\cap\mathbb Z^2\subseteq A_n$ and $A_n\subseteq\{\|z\|_2\le r+C\sqrt r\log(2+r)\}$ for every initial rotor configuration.)
-- source:
--   QED open problem QED-E115, https://floration.github.io/QED/#QED-E115

import Mathlib
import Definitions.hex_76.hex_b1.Def_QED_E115

namespace OpenProblems.QEDE115
theorem claim : Claim := by sorry
end OpenProblems.QEDE115
