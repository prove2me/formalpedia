-- Prove2me | Theorems.hex_3a.hex_74.Thm_GlobalTheory_OmegaHT_genSt_of_ringSt
-- name    : GlobalTheory.OmegaHT.genSt_of_ringSt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T22:55:56.4079+00:00
-- url     : https://prove2.me/theorems/3a74f2c5-6216-5fdc-aebb-914b03658d7a
-- title:
--   Omega HT: gen St of ring St
-- statement:
--   The Omega HT construction uses the gen St of ring St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaGeneratedOfRing.lean#L72-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaGeneratedOfRing.lean#L72-L131

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_ab.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalFiniteModelOfExtension
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_20.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisOfSplitTorsion
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_3e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaGeneratedOfRing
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Vert GlobalTheory.GroupBplus GlobalTheory.BplusDescent
open GlobalTheory.LineNorm (IsTanBasis)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.OmegaHT

theorem GlobalTheory.OmegaHT.genSt_of_ringSt : RingSt → GenSt := by sorry
