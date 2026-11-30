-- Prove2me | Theorems.hex_44.hex_ec.Thm_FullHolant_Supplement_remark_F_5_3_exact_gadgets
-- name    : FullHolant.Supplement.remark_F_5_3_exact_gadgets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:16.951546+00:00
-- url     : https://prove2.me/theorems/44eccb89-404b-5b68-8510-3f1f61c35d52
-- title:
--   Remark F.5.3 — in an $X$-gadget over $\mathrm{EXACT}^4_3,\mathrm{EXACT}^4_1$ every supported boundary has half-charge $n_3-n_1$, so no mountain arises
-- statement:
--   Consider a fixed gadget built from vertices labelled $\mathrm{EXACT}^4_3$ or $\mathrm{EXACT}^4_1$, where $\mathrm{EXACT}^4_j(x)=\mathbf 1[\mathrm{wt}(x)=j]$, and internal $X$ edges. Each vertex $v$ has exactly four half-edges. Each internal edge joins two distinct half-edges and requires their bits to differ, and the remaining half-edges are dangling. A boundary input is supported exactly when it extends to an assignment $x$ of all half-edges satisfying every edge and every vertex. Let $n_3,n_1$ be the numbers of $\mathrm{EXACT}^4_3$- and $\mathrm{EXACT}^4_1$-vertices, and let $D$ be the set of dangling half-edges.
--   1. **Charge conservation.** For every such assignment $x$,
--   $$\sum_{h\in D}(2x_h-1)=2(n_3-n_1).$$
--   Equivalently, the half-charge $\chi=\mathrm{wt}-|D|/2$ of the boundary input equals $n_3-n_1$.
--   2. **No mountain.** If the boundary input $0^{D}$ and the boundary input $1^{D}$ are both supported, then $D=\emptyset$. Hence such a gadget never has both nonzero endpoints of a mountain of positive height.
--
--   This is Remark F.5.3. The signatures $\{\mathrm{EXACT}^4_3,\mathrm{EXACT}^4_1\}$ have single supported half-charges $1$ and $-1$, so the pinning alternative in Lemma F.5.2 cannot be avoided: a mountain is not obtainable from them by a fixed $X$-gadget.
--
--   **Formalization Note.** Half-edges form a finite type $H$ with a vertex map $H\to V$, each fibre of size four. The labels are $\mathrm{lab}:V\to\{\mathrm{true},\mathrm{false}\}$, with true meaning $\mathrm{EXACT}^4_3$. Internal edges are a finite type $E$ with endpoint maps $e_1,e_2$, and $\mathrm{Sum.elim}\,e_1\,e_2$ is injective, so no half-edge lies on two edges. The dangling half-edges are those outside its image.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Remark F.5.3 ('In a fixed gadget built directly from them using X edges, charge conservation fixes the half-charge of every supported boundary input: it is the number of EXACT^4_3-vertices minus the number of EXACT^4_1-vertices. Such a gadget cannot have both endpoints of a mountain.'), p.F-27 (PDF p.45).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem remark_F_5_3_exact_gadgets {H V E : Type} [Fintype H] [Fintype V] [Fintype E] [DecidableEq H] [DecidableEq V]
    (vert : H → V) (lab : V → Bool)
    (hdeg : ∀ v, (univ.filter (fun h => vert h = v)).card = 4)
    (e₁ e₂ : E → H) (hinj : Function.Injective (Sum.elim e₁ e₂)) :
    (∀ x : H → Bool, (∀ e, x (e₂ e) = !x (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ x h = true)).card = if lab v then 3 else 1) →
      ∑ h ∈ univ.filter (fun h => h ∉ univ.image (Sum.elim e₁ e₂)),
          (2 * (if x h then (1 : ℤ) else 0) - 1) =
        2 * (((univ.filter (fun v => lab v = true)).card : ℤ) -
          (univ.filter (fun v => lab v = false)).card)) ∧
    (∀ x y : H → Bool, (∀ e, x (e₂ e) = !x (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ x h = true)).card = if lab v then 3 else 1) →
      (∀ e, y (e₂ e) = !y (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ y h = true)).card = if lab v then 3 else 1) →
      (∀ h ∉ univ.image (Sum.elim e₁ e₂), x h = false) →
      (∀ h ∉ univ.image (Sum.elim e₁ e₂), y h = true) →
      univ.filter (fun h => h ∉ univ.image (Sum.elim e₁ e₂)) = ∅) := by sorry

end FullHolant.Supplement
