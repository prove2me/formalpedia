-- Prove2me | Theorems.hex_05.hex_31.Thm_PeterfalviProblem_FrobFam_comp
-- name    : PeterfalviProblem.FrobFam.comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:28.619806+00:00
-- url     : https://prove2.me/theorems/053144d4-c195-4756-8818-0ac1aa007e86
-- title:
--   Frob Fam: comp
-- statement:
--   Composition keeps a family Frobenius-closed, because `(x + y)^{pʲ} = x^{pʲ} + y^{pʲ}`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L341-L345
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L341-L345

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open PeterfalviProblem.FrobFam
variable {data : Witness p q G} {e : ℕ}

theorem PeterfalviProblem.FrobFam.comp {A B C X₁ Y₁ X₂ Y₂ : GaloisField p q} (h₁ : FrobFam data e A B X₁ Y₁)
    (h₂ : FrobFam data e B C X₂ Y₂) : FrobFam data e A C (X₁ + X₂) (Y₁ + Y₂) := by sorry
