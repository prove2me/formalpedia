-- Prove2me | Theorems.hex_3b.hex_92.Thm_GlobalTheory_FunObj_fPsiPhi_add
-- name    : GlobalTheory.FunObj.fPsiPhi_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:02:00.368483+00:00
-- url     : https://prove2.me/theorems/3b92108c-b6da-5511-b57e-f5cf1aa33476
-- title:
--   Fun Obj: f Psi Phi add
-- statement:
--   The Fun Obj construction uses the f Psi Phi add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BplusOfEquivariant.lean#L340-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BplusOfEquivariant.lean#L340-L351

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {G : GridData L sc}
variable (W : G.Weil) (M : Vol G)
variable {X Y Z : Node}

theorem GlobalTheory.FunObj.fPsiPhi_add {ρ : G.RealVec} {c : CoefA (G.V (.top 0))} {ξ : Module.Dual ℂ c.W}
    {Ψ : Bridge.Gf (G.V (.top 0)) → c.W} {Φ : G.Datum} {u u' : GA D (Yc D 0) → ℂ}
    (h : FConv W M ρ ξ Ψ Φ u) (h' : FConv W M ρ ξ Ψ Φ u') :
    fPsiPhi W M ρ ξ Ψ Φ (u + u') = fPsiPhi W M ρ ξ Ψ Φ u + fPsiPhi W M ρ ξ Ψ Φ u' := by sorry
