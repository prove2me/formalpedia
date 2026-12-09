-- Prove2me | Theorems.hex_0c.hex_6d.Thm_MindUpload_FilterCommute_exactProjectionOrderDiagnostics
-- name    : MindUpload.FilterCommute.exactProjectionOrderDiagnostics
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T18:30:09.434697+00:00
-- url     : https://prove2.me/theorems/0c6d5274-1aec-5b68-8871-e760cc6fabff
-- title:
--   Exactly what magnitude-only logs reveal about the order of two projection filters
-- statement:
--   Consider an idealized EEG preprocessing check in a two-dimensional rational coordinate system. Two artifact-removal steps subtract the orthogonal projections onto $u=(1,0)$ and $v=(c,s)$, respectively, where $c^2+s^2=1$ and $s\ne0$. For an input $x$, denote the outputs after applying first the $u$ step and then the $v$ step, and in the reverse order, by $y$ and $z$. The single-step log retained only the magnitudes $a=|u\cdot x|$ and $b=|v\cdot x|$; the signs and the original input are unavailable. Squared Euclidean norm is the energy score.
--
--   For given nonnegative rational $a,b$ and candidate rational values $G,H$, prove that a compatible input with energy gap $G=\|y\|^2-\|z\|^2$ and squared output discrepancy $H=\|y-z\|^2$ exists if and only if
--   $$G=c^2(b^2-a^2),\qquad
--   H\in\{c^2(a^2+b^2-2cab),\ c^2(a^2+b^2+2cab)\}.$$
--   Both choices for $H$ are attainable, although they may coincide. With $c=3/5$, $s=4/5$, $a=1$ and $b=2$, the gap is always $27/25$, but the discrepancy can be either $117/125$ or $333/125$.
--
--   The public project motivates checking preprocessing separately from downstream performance. This toy model isolates what missing coefficient signs do and do not affect. It does not imply that projections remove genuine artifacts, preserve neural signals, or represent the project's deployed filters.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.FilterCommute

def dot (c s : ℚ) (x : ℚ × ℚ) : ℚ := c*x.1+s*x.2

def cutA (x : ℚ × ℚ) : ℚ × ℚ := (0,x.2)

def cutB (c s : ℚ) (x : ℚ × ℚ) : ℚ × ℚ :=
  (x.1-c*dot c s x,x.2-s*dot c s x)

def energy (x : ℚ × ℚ) : ℚ := x.1^2+x.2^2

def gap (c s : ℚ) (x : ℚ × ℚ) : ℚ :=
  energy (cutB c s (cutA x)) - energy (cutA (cutB c s x))

def discrepancy (c s : ℚ) (x : ℚ × ℚ) : ℚ :=
  let y := cutB c s (cutA x)
  let z := cutA (cutB c s x)
  energy (y.1-z.1,y.2-z.2)

end MindUpload.FilterCommute

namespace MindUpload.FilterCommute

theorem exactProjectionOrderDiagnostics (c s a b G H : ℚ) (h : c^2+s^2=1)
    (hs : s ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x : ℚ × ℚ, |x.1|=a ∧ |dot c s x|=b ∧
      gap c s x=G ∧ discrepancy c s x=H) ↔
    G=c^2*(b^2-a^2) ∧
    (H=c^2*(a^2+b^2-2*c*a*b) ∨ H=c^2*(a^2+b^2+2*c*a*b)) := by sorry

end MindUpload.FilterCommute
