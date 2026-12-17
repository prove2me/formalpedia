-- Prove2me | Theorems.hex_30.hex_3d.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_unitAt_genAt_mul
-- name    : GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv.unitAt_genAt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:02:54.002614+00:00
-- url     : https://prove2.me/theorems/303de7af-3920-51ab-953a-ac7c9d365f91
-- title:
--   Graded Inv: unit At gen At mul
-- statement:
--   The Graded Inv construction uses the unit At gen At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LgOfSingleNegOneEqNeg.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LgOfSingleNegOneEqNeg.lean#L30-L35

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GradedLogInvariants
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option autoImplicit false
open GradedLogInvariants.GlobalTheory GradedLogInvariants.GlobalTheory.CompanionTheory GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv.unitAt_genAt_mul (D D' : Y.Dv) (hD : D' = -D) (x : Y.X) : UnitAt x (genAt D' x * genAt D x) := by sorry
