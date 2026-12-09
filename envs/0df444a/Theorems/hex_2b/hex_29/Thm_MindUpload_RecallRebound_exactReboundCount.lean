-- Prove2me | Theorems.hex_2b.hex_29.Thm_MindUpload_RecallRebound_exactReboundCount
-- name    : MindUpload.RecallRebound.exactReboundCount
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T20:35:15.673159+00:00
-- url     : https://prove2.me/theorems/2b29458d-8eba-5f35-b346-83946a53fd7b
-- title:
--   Exact rebound counts from three recall totals and one pooled switch count
-- statement:
--   The same $n$ items are tested for recall at three successive visits, with success or failure recorded each time. The identities of items across visits are no longer available. The report gives the numbers of successes $A,B,C$ at the three visits, and a pooled count $D$ of changes across the first-to-second and second-to-third gaps. An item changing in both gaps contributes twice to $D$. A rebound is the pattern success, failure, success. All counts are integers and $0\le A,B,C\le n$.
--
--   Given a proposed integer rebound count $k$, define
--   $$
--   K=\left\lfloor\frac{D+A+C-2B}{2}\right\rfloor,\quad
--   L_X=\max(0,A-B),\quad U_X=\min(A,n-B),\quad
--   L_Y=\max(0,C-B),\quad U_Y=\min(C,n-B).
--   $$
--   Prove that a compatible history with exactly $k$ rebounds exists if and only if
--   $$
--   \begin{aligned}
--   2K&=D+A+C-2B,\
--   k&\ge\max(0,K-(n-B)),\
--   \max(k,L_X)&\le U_X,\
--   \max(k,L_Y)&\le U_Y,\
--   \max(k,L_X)+\max(k,L_Y)&\le K\le U_X+U_Y.
--   \end{aligned}
--   $$
--   For example, $n=4$, $A=B=C=2$, and $D=4$ allow exactly $0$ or $1$ rebounds.
--
--   The public ENGRAM exercise motivates distinguishing recall at multiple delays. This bookkeeping model concerns repeated tests of the same items, not the project's example with separate groups. It makes no independence assumption, does not recover individual histories, and cannot tell whether a rebound is due to testing, learning, or measurement variation.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Int.Basic

namespace MindUpload.RecallRebound

structure History where
  n000 : ℤ
  n001 : ℤ
  n010 : ℤ
  n011 : ℤ
  n100 : ℤ
  n101 : ℤ
  n110 : ℤ
  n111 : ℤ

def Valid (h : History) : Prop :=
  0 ≤ h.n000 ∧ 0 ≤ h.n001 ∧ 0 ≤ h.n010 ∧ 0 ≤ h.n011 ∧
  0 ≤ h.n100 ∧ 0 ≤ h.n101 ∧ 0 ≤ h.n110 ∧ 0 ≤ h.n111

def population (h : History) : ℤ :=
  h.n000+h.n001+h.n010+h.n011+h.n100+h.n101+h.n110+h.n111

def first (h : History) : ℤ := h.n100+h.n101+h.n110+h.n111
def middle (h : History) : ℤ := h.n010+h.n011+h.n110+h.n111
def last (h : History) : ℤ := h.n001+h.n011+h.n101+h.n111

def switches (h : History) : ℤ :=
  h.n001+2*h.n010+h.n011+h.n100+2*h.n101+h.n110

def Lo (nMiddle endpoint : ℤ) : ℤ := max 0 (endpoint-nMiddle)
def Hi (n nMiddle endpoint : ℤ) : ℤ := min endpoint (n-nMiddle)

end MindUpload.RecallRebound

namespace MindUpload.RecallRebound

theorem exactReboundCount (n A B C D k : ℤ)
    (hn : 0 ≤ n) (ha : 0 ≤ A ∧ A ≤ n) (hb : 0 ≤ B ∧ B ≤ n)
    (hc : 0 ≤ C ∧ C ≤ n) :
    (∃ h : History, Valid h ∧ population h=n ∧ first h=A ∧ middle h=B ∧
      last h=C ∧ switches h=D ∧ h.n101=k) ↔
    let K := (D+A+C-2*B)/2
    2*K=D+A+C-2*B ∧
    max 0 (K-(n-B)) ≤ k ∧
    max k (Lo B A) ≤ Hi n B A ∧ max k (Lo B C) ≤ Hi n B C ∧
    max k (Lo B A) + max k (Lo B C) ≤ K ∧ K ≤ Hi n B A + Hi n B C := by sorry

end MindUpload.RecallRebound
