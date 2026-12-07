-- Prove2me | Theorems.hex_08.hex_9e.Thm_PositivityTheory_ThKW_LatRepA_coord_latOF
-- name    : PositivityTheory.ThKW.LatRepA.coord_latOF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:10.996206+00:00
-- url     : https://prove2.me/theorems/089e3d96-0c5c-51e8-a7f3-38fd75d89006
-- title:
--   Lat Rep A: coord lat OF
-- statement:
--   The Lat Rep A construction uses the coord lat OF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatRepA.lean#L250-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/LatRepA.lean#L250-L266

import Definitions.hex_dc.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_GoodLat
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
import Definitions.hex_a9.hex_3d.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF
open PositivityTheory PositivityTheory.ThKW
open PositivityTheory.ThKW.LatRepA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
set_option linter.unusedSectionVars false

theorem PositivityTheory.ThKW.LatRepA.coord_latOF {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {l : Matrix (Fin nT) (Fin nS) E →ₗ[F] F}
    (hl : ∀ x ∈ Λ, ∃ o : 𝓞 F, l x = o) {z : WOF F E nS nT} (hz : z ∈ latOF F E nS nT Λ) :
    ∃ β ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 F) F, coordM (AF F) l z = pairA F 0 β := by sorry
