-- Prove2me | Theorems.hex_12.hex_62.Thm_GlobalTheory_LineQuot_bijective_of_basis_unit
-- name    : GlobalTheory.LineQuot.bijective_of_basis_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:38.367578+00:00
-- url     : https://prove2.me/theorems/126215e7-b53d-5387-b55f-da87a7c08c4d
-- title:
--   Line Quot: bijective of basis unit
-- statement:
--   The Line Quot construction uses the bijective of basis unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointlyEpiSectionsGenerate.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JointlyEpiSectionsGenerate.lean#L15-L31

import Mathlib
import Definitions.hex_ed.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmpNaturality
import Definitions.hex_d0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointlyEpiSectionsGenerate
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LineQuot
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.LB (resG_resG)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineQuot

theorem GlobalTheory.LineQuot.bijective_of_basis_unit {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (B' : Module.Basis (Fin 1) R M) (B : Module.Basis (Fin 1) R N)
    (f : M →ₗ[R] N) (u : Rˣ) (h : f (B' 0) = (u : R) • B 0) : Function.Bijective f := by sorry
