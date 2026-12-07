-- Prove2me | Theorems.hex_35.hex_94.Thm_GlobalTheory_TrueGeo_exists_finprod_valAt_eq
-- name    : GlobalTheory.TrueGeo.exists_finprod_valAt_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:45:38.837592+00:00
-- url     : https://prove2.me/theorems/3594b850-2fef-5927-916d-5eb709b50a06
-- title:
--   True Geo: exists finprod val At eq
-- statement:
--   The True Geo construction uses the exists finprod val At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtEqOfResidueFieldHom.lean#L29-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValAtEqOfResidueFieldHom.lean#L29-L79

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_dc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtEqOfResidueFieldHom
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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo

theorem GlobalTheory.TrueGeo.exists_finprod_valAt_eq (F : Type) [Field F] [NumberField F] (Y : Var F) (x : Y.X)
    (hx : IsClosed ({x} : Set Y.X)) (f : Y.Fn) (hf : UnitAt x f) :
    ∃ N : F, N ≠ 0 ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : F →+* K),
      {y : {y : Sp K ⟶ Y.X // y ≫ Y.str = spMap φ} | below y.1 = x}.Finite ∧
      ∏ᶠ (y : {y : Sp K ⟶ Y.X // y ≫ Y.str = spMap φ}) (_ : below y.1 = x), valAt y.1 f = φ N := by sorry
