-- Prove2me | Theorems.hex_23.hex_e8.Thm_OAI_C0Absorption_finiteEmbed_block_outside
-- name    : OAI.C0Absorption.finiteEmbed_block_outside
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T22:32:13.390073+00:00
-- url     : https://prove2.me/theorems/23e84414-f08b-4f30-8fbe-b5e744cf6c08
-- title:
--   Finite embedding vanishes on blocks of higher level
-- statement:
--   For $N\in\mathbb N$ the finite model $\mathbb R^{\Lambda_N}$ has one row coordinate for each $i\le N$ and one coordinate for each block element of each level $(i,n)$ with $i,n\le N$, with the sup norm; the finite embedding places these coordinates at their row and label positions in $c_0$, an isometry. Let $x\in\mathbb R^{\Lambda_N}$ and let $\gamma$ be a label whose level $(i,n)$ satisfies $i>N$ or $n>N$. Then the embedded vector has
--   $$
--   (\iota_Nx)_{\mathrm{label}(\gamma)}=0 .
--   $$
--
--   The embedded finite model is supported on rows and blocks of level at most $N$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/C0Absorption/Finite.lean#L119-L132

import Mathlib
import Definitions.hex_74.hex_54.Def_C0Absorption
import Definitions.hex_49.hex_bc.Def_OAI_Analysis_C0Absorption_Molecules
import Definitions.hex_ab.hex_b1.Def_OAI_Analysis_C0Absorption_Norm
import Definitions.hex_0d.hex_fd.Def_OAI_Analysis_C0Absorption_Completion
import Definitions.hex_33.hex_13.Def_OAI_Analysis_C0Absorption_Signs
import Definitions.hex_61.hex_56.Def_OAI_Analysis_C0Absorption_Lists
import Definitions.hex_47.hex_a2.Def_OAI_Analysis_C0Absorption_Pairings
import Definitions.hex_86.hex_6d.Def_OAI_Analysis_C0Absorption_Localization
import Definitions.hex_d3.hex_aa.Def_OAI_Analysis_C0Absorption_Coordinates
import Definitions.hex_df.hex_79.Def_OAI_Analysis_C0Absorption_Triangular
import Definitions.hex_64.hex_1f.Def_OAI_Analysis_C0Absorption_Tests
import Definitions.hex_64.hex_71.Def_OAI_Analysis_C0Absorption_Duality
import Definitions.hex_22.hex_51.Def_OAI_Analysis_C0Absorption_Selection
import Definitions.hex_78.hex_64.Def_OAI_Analysis_C0Absorption_Supports
import Definitions.hex_f0.hex_f4.Def_OAI_Analysis_C0Absorption_Operations
import Definitions.hex_72.hex_62.Def_OAI_Analysis_C0Absorption_Detection
import Definitions.hex_15.hex_db.Def_OAI_Analysis_C0Absorption_Grid
import Definitions.hex_62.hex_4a.Def_OAI_Analysis_C0Absorption_Weights
import Definitions.hex_b8.hex_4d.Def_OAI_Analysis_C0Absorption_Angles
import Definitions.hex_5b.hex_f9.Def_OAI_Analysis_C0Absorption_Blocks
import Definitions.hex_d7.hex_8c.Def_OAI_Analysis_C0Absorption_Correction
import Definitions.hex_21.hex_88.Def_OAI_Analysis_C0Absorption_Frozen
import Definitions.hex_e6.hex_0a.Def_OAI_Analysis_C0Absorption_Tags
import Definitions.hex_f0.hex_92.Def_OAI_Analysis_C0Absorption_Operators
import Definitions.hex_ab.hex_ab.Def_OAI_Analysis_C0Absorption_Shift
import Definitions.hex_49.hex_da.Def_OAI_Analysis_C0Absorption_Space
import Definitions.hex_b9.hex_2f.Def_OAI_Analysis_C0Absorption_Finite

open OAI OAI.C0Absorption
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
open NormedSpace
open Set Filter Topology NormedSpace
open scoped NNReal BigOperators ZeroAtInfty

theorem OAI.C0Absorption.finiteEmbed_block_outside {N : ℕ} (x : FInput N) (γ : Label)
    (hγ : N < γ.level.1 ∨ N < γ.level.2) : finiteEmbed N x (labelIndex γ)=0 := by sorry
