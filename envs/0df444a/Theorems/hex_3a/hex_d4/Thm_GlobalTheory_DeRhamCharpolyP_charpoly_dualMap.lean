-- Prove2me | Theorems.hex_3a.hex_d4.Thm_GlobalTheory_DeRhamCharpolyP_charpoly_dualMap
-- name    : GlobalTheory.DeRhamCharpolyP.charpoly_dualMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T04:56:49.316023+00:00
-- url     : https://prove2.me/theorems/3ad42930-7b9e-5d38-b317-a47406d53a4a
-- title:
--   De Rham Charpoly P: charpoly dual Map
-- statement:
--   The De Rham Charpoly P construction uses the charpoly dual Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyDeRhamHomologyAbelianVarietyCharP.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyDeRhamHomologyAbelianVarietyCharP.lean#L68-L73

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ed.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMapEq
import Definitions.hex_d3.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionTowerAndHeightEqTwoDim
import Definitions.hex_d3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTheoryMu
import Definitions.hex_73.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamVectorExtension
import Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyAbelianVarietyCharP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DeRhamCharpolyP

theorem GlobalTheory.DeRhamCharpolyP.charpoly_dualMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module.Finite K (Module.Dual K V)] (f : Module.End K V) : (f.dualMap).charpoly = f.charpoly := by sorry
