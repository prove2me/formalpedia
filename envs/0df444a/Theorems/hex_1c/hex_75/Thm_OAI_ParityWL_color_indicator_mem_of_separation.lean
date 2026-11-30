-- Prove2me | Theorems.hex_1c.hex_75.Thm_OAI_ParityWL_color_indicator_mem_of_separation
-- name    : OAI.ParityWL.color_indicator_mem_of_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T04:53:49.868924+00:00
-- url     : https://prove2.me/theorems/1c758bac-9a3c-4b27-bbf5-9b09ec12e238
-- title:
--   A subalgebra whose colour-invariant elements separate colours contains every colour-class indicator
-- statement:
--   Let $X$ be a finite set, let $D$ be a set with decidable equality, and let $c\colon X\to D$ be a colouring. Let $\mathcal{A}$ be a $\mathbb{Q}$-subalgebra of the algebra $\mathbb{Q}^X$ of all functions $X\to\mathbb{Q}$ with pointwise operations; in particular $\mathcal{A}$ contains the constant function $\mathbf 1$ and is closed under sums, scalar multiples and products. Call $f\in\mathcal{A}$ *colour-invariant* if $c(z)=c(w)$ implies $f(z)=f(w)$.
--
--   **Theorem.** Suppose that colour-invariant elements of $\mathcal{A}$ separate colours: for all $x,y\in X$ with $c(x)\neq c(y)$ there is a colour-invariant $f\in\mathcal{A}$ with $f(x)\neq f(y)$. Then for every $d\in D$ the indicator of the colour class of $d$ belongs to $\mathcal{A}$:
--   $$
--   \mathbf 1_{c=d}\in\mathcal{A},\qquad \mathbf 1_{c=d}(x)=\begin{cases}1,& c(x)=d,\\ 0,& c(x)\neq d.\end{cases}
--   $$
--
--   This is a finite interpolation principle: to show that all colour classes are expressible in an algebra of functions, it suffices to separate any two colours by a colour-invariant element. It is applied with $\mathcal{A}$ the algebra spanned by rooted-test counts and $c$ an atomic type or a Weisfeiler–Leman colour.
--
--   **Formalization Note** The colouring takes values in an arbitrary type `D` with `DecidableEq D`, and $\mathcal{A}$ is a `Subalgebra` of the rational-valued functions on the `Fintype` `X`. If no point has colour $d$ the indicator is the zero function.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/ParityLifts/Interpolation.lean#L13-L47

import Mathlib
import Definitions.hex_33.hex_85.Def_ParityLifts
import Definitions.hex_da.hex_fb.Def_OAI_Combinatorics_ParityLifts_LiftCounts
import Definitions.hex_b0.hex_00.Def_OAI_Combinatorics_ParityLifts_WeightedDual
import Definitions.hex_0f.hex_91.Def_OAI_Combinatorics_ParityLifts_Masses
import Definitions.hex_5e.hex_b6.Def_OAI_Combinatorics_ParityLifts_BaseLabels
import Definitions.hex_53.hex_11.Def_OAI_Combinatorics_ParityLifts_BalancedBags
import Definitions.hex_2c.hex_9a.Def_OAI_Combinatorics_ParityLifts_DecompositionCuts
import Definitions.hex_6b.hex_e7.Def_OAI_Combinatorics_ParityLifts_Witnesses
import Definitions.hex_2d.hex_29.Def_OAI_Combinatorics_ParityLifts_BagTrees
import Definitions.hex_4d.hex_89.Def_OAI_Combinatorics_ParityLifts_TagSizes
import Definitions.hex_65.hex_83.Def_OAI_Combinatorics_ParityLifts_Detection
import Definitions.hex_55.hex_90.Def_OAI_Combinatorics_ParityLifts_RankedTrees
import Definitions.hex_4b.hex_3a.Def_OAI_Combinatorics_ParityLifts_RootedTests
import Definitions.hex_18.hex_78.Def_OAI_Combinatorics_ParityLifts_GlueTrees
import Definitions.hex_76.hex_c6.Def_OAI_Combinatorics_ParityLifts_GlueVertices
import Definitions.hex_99.hex_07.Def_OAI_Combinatorics_ParityLifts_Rerooting
import Definitions.hex_7b.hex_96.Def_OAI_Combinatorics_ParityLifts_TestAlgebra
import Definitions.hex_22.hex_40.Def_OAI_Combinatorics_ParityLifts_Interpolation

open OAI OAI.ParityWL
open scoped BigOperators
open scoped Classical

theorem OAI.ParityWL.color_indicator_mem_of_separation {X D : Type} [Fintype X] [DecidableEq D]
    (A : Subalgebra ℚ (X → ℚ)) (c : X → D)
    (hsep : ∀ x y, c x ≠ c y → ∃ f ∈ A,
      (∀ z w, c z = c w → f z = f w) ∧ f x ≠ f y) (d : D) :
    (fun x => if c x = d then (1 : ℚ) else 0) ∈ A := by sorry
