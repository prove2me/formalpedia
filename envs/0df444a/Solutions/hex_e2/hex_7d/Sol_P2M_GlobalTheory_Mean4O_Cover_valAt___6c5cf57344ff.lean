-- Prove2me | solution 1 for P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:03:47.454482+00:00
-- url     : https://prove2.me/submissions/b38387a4-1722-4a67-83f4-d4d9b0fd18f9

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNegStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Theorems.hex_74.hex_40.Thm_GlobalTheory_T_cover_function_field_map_eq
import Theorems.hex_25.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_valAt_fnMap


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
namespace GlobalTheory.Mean4O.Cover
theorem _root_.solution {K : Type} [Field K] (z : Sp K ⟶ V.G) {f : Y.Fn} (h : RegAt (V.π (below z)) f) :
    valAt z (V.φ f) = valAt (z ≫ V.π) f := by
  obtain ⟨hη, e⟩ := GlobalTheory.T.cover_function_field_map_eq V
  rw [e]
  exact SmallSec.valAt_fnMap V.π hη z h
end GlobalTheory.Mean4O.Cover
