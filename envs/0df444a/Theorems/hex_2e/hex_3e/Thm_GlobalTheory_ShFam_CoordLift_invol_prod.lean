-- Prove2me | Theorems.hex_2e.hex_3e.Thm_GlobalTheory_ShFam_CoordLift_invol_prod
-- name    : GlobalTheory.ShFam.CoordLift.invol_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:36.322157+00:00
-- url     : https://prove2.me/theorems/2e3e01bf-e1fa-5e2e-81e5-1ddf5a7b7616
-- title:
--   Coord Lift: invol prod
-- statement:
--   The Coord Lift construction uses the invol prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagComponentFramePointRelation.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagComponentFramePointRelation.lean#L17-L20

import Mathlib
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLUBRangeOfMatch
import Definitions.hex_68.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeGenericAffineOpen
import Definitions.hex_85.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagComponentFramePointRelation
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.DeKeyTrue GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CoordLift

theorem GlobalTheory.ShFam.CoordLift.invol_prod {ι : Type} [Fintype ι] (ψ : ℂ →+* ℂ) (hψ : ∀ z, ψ (ψ z) = z) (t : ι → ℂˣ) (n : ι → ℤ) (a : ℂ) :
    ψ (((∏ z, (Units.map ψ.toMonoidHom (t z)) ^ n z : ℂˣ) : ℂ) * ψ a) =
      a * ((∏ z, t z ^ (-(-n z)) : ℂˣ) : ℂ) := by sorry
