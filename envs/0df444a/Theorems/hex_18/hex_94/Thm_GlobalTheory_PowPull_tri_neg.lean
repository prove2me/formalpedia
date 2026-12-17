-- Prove2me | Theorems.hex_18.hex_94.Thm_GlobalTheory_PowPull_tri_neg
-- name    : GlobalTheory.PowPull.tri_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:29:39.477619+00:00
-- url     : https://prove2.me/theorems/189445a2-9ec2-50fc-9101-ac824663433f
-- title:
--   Pow Pull: tri neg
-- statement:
--   The Pow Pull construction uses the tri neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardPullbackZpowEqMumfordFormula.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechPicardPullbackZpowEqMumfordFormula.lean#L22-L26

import Mathlib
import Definitions.hex_f2.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiMapFst
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_93.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPullOfRigOfSym
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_08.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackZpowEqMumfordFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleGen
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowPull

theorem GlobalTheory.PowPull.tri_neg (n : ℤ) : tri (-n) = tri n - n := by sorry
