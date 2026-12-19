-- Prove2me | Theorems.hex_2e.hex_75.Thm_QW02_deletion
-- name    : QW02.deletion
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-19T15:45:54.638177+00:00
-- url     : https://prove2.me/theorems/2e75bd2b-45ef-576d-93e5-866f59d54c62
-- title:
--   A single isometry for all retained histories
-- statement:
--   Let $p$ be prime, $L\ge 2$ and $H=\{A,0,\ldots,L\}$. For any omitted history $a\in H$, there is one complex isometry $V$ from the logical site to the full input with $V^\dagger V=I_p$. For every $h\ne a$ there is a finite trace-preserving decoder on the two receiver sites such that encoding by $X\mapsto VXV^\dagger$, applying history $h$, and decoding returns $X$ for every complex $p\times p$ matrix. The isometry may depend on $a$ and is shared across the retained histories.
-- source:
--   Common quantum encoders for n histories. Private AI-assisted research note prepared for Matthew Protti, 17 December 2026, Theorem 2, pages 3–4.

import Definitions.hex_ab.hex_0d.Def_QW02_coverable

namespace QW02
open PathBranches PathJoint
open scoped Matrix

theorem deletion (p L : ℕ) [Fact p.Prime] (hL : 2 ≤ L) (lost : History L) :
    ∃ V : Encoding L p, Vᴴ * V = 1 ∧
      ∀ h, h ≠ lost → JointExact (fun _ : Fin 1 => V) h := by sorry

end QW02
