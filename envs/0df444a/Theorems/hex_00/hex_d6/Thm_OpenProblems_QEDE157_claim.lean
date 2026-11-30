-- Prove2me | Theorems.hex_00.hex_d6.Thm_OpenProblems_QEDE157_claim
-- name    : OpenProblems.QEDE157.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T10:48:02.339716+00:00
-- url     : https://prove2.me/theorems/00d67d37-6ddd-520c-ae82-902e689b55cc
-- title:
--   Square-free words from lists of size three
-- statement:
--   Claim: for every sequence $(A_i)_{i\ge1}$ of sets $A_i\subseteq\mathbb N$ with $|A_i|=3$, there exists $w:\mathbb N_{\ge1}\to\mathbb N$ with $w(i)\in A_i$ for all $i$, such that there are no $i,k\ge1$ with $w(i+j)=w(i+k+j)$ for all $0\le j<k$. (By compactness, this is equivalent to the same statement for every finite length; that is, the Thue choice number of the path is $3$.)
-- source:
--   QED open problem QED-E157, https://floration.github.io/QED/#QED-E157

import Mathlib
import Definitions.hex_5d.hex_d1.Def_QED_E157

namespace OpenProblems.QEDE157
theorem claim : Claim := by sorry
end OpenProblems.QEDE157
