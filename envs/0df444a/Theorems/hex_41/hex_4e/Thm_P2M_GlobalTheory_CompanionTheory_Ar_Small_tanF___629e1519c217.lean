-- Prove2me | Theorems.hex_41.hex_4e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Small_tanF___629e1519c217
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Small_tanF___629e1519c217
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:19.181386+00:00
-- url     : https://prove2.me/theorems/414e970c-f8f8-5a45-869d-8e96db2a0b14
-- title:
--   P2 M Global Theory Companion Theory Ar Small tan F   629e1519c217: P2 M Global Theory Companion Theory Ar Small tan F   629e1519c217
-- statement:
--   The P2 M Global Theory Companion Theory Ar Small tan F   629e1519c217 construction uses the P2 M Global Theory Companion Theory Ar Small tan F   629e1519c217 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean#L140-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ConjEmbRtOfNe.lean#L140-L142

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open Formalism.L2.Pj (FrPt FrMap Rul evR sOf embK Ix FromTest EvalWD IsNatural TRing)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
variable {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {S : Type} [CommRing S] [Algebra c.F S]
variable (Y : Model Xo c β)

theorem P2M_GlobalTheory_CompanionTheory_Ar_Small_tanF___629e1519c217 (y : FrPt Xo c S) (τ : E →+* ℂ) (i : Fin (D.mult τ)) :
    tanF Y y τ i ≫ Y.m0.toSABMap.φ = y.u τ i := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Small».«tanF_φ» := P2M_GlobalTheory_CompanionTheory_Ar_Small_tanF___629e1519c217
