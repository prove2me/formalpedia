-- Prove2me | Theorems.hex_18.hex_9b.Thm_P2M_GlobalTheory_Mean4O_Cover_regAt___c99f364cd59c
-- name    : P2M_GlobalTheory_Mean4O_Cover_regAt___c99f364cd59c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:50:39.873336+00:00
-- url     : https://prove2.me/theorems/189b1a9a-3e50-5de8-9a16-2d54356e21c8
-- title:
--   P2 M Global Theory Mean4 O Cover reg At   c99f364cd59c: P2 M Global Theory Mean4 O Cover reg At   c99f364cd59c
-- statement:
--   The P2 M Global Theory Mean4 O Cover reg At   c99f364cd59c construction uses the P2 M Global Theory Mean4 O Cover reg At   c99f364cd59c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModelInducesRootMetric.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeModelInducesRootMetric.lean#L22-L28

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNegStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)

theorem P2M_GlobalTheory_Mean4O_Cover_regAt___c99f364cd59c {x : V.G} {f : Y.Fn} (h : RegAt (V.π x) f) : RegAt x (V.φ f) := by sorry

alias «GlobalTheory».«Mean4O».«Cover».«regAt_φ» := P2M_GlobalTheory_Mean4O_Cover_regAt___c99f364cd59c
