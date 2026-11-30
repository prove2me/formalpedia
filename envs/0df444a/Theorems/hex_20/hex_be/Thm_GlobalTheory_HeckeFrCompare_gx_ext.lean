-- Prove2me | Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
-- name    : GlobalTheory.HeckeFrCompare.gx_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T14:44:25.043769+00:00
-- url     : https://prove2.me/theorems/20be9a7b-05c2-4b0e-b8e3-ae0cf6368efa
-- title:
--   Hecke Fr Compare: gx ext
-- statement:
--   The Hecke Fr Compare construction uses the gx ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HkRelFrOfTransportIff.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HkRelFrOfTransportIff.lean#L59-L62

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeFr
import Definitions.hex_e5.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_FibrePushforward
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeFrCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {Ω : Type} [CommRing Ω]

theorem GlobalTheory.HeckeFrCompare.gx_ext {x : Sp Ω ⟶ Xo.X} {T : Scheme.{0}} {f g : T ⟶ Gx x}
    (h₁ : f ≫ (fst (Over.mk x) Xo.univ.t.G).left = g ≫ (fst (Over.mk x) Xo.univ.t.G).left)
    (h₂ : f ≫ (snd (Over.mk x) Xo.univ.t.G).left = g ≫ (snd (Over.mk x) Xo.univ.t.G).left) : f = g := by sorry
