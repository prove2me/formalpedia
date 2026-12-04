-- Prove2me | Theorems.hex_2e.hex_9a.Thm_Formalism_L2_SG_Pf_RegroupPf_nlam_srat
-- name    : Formalism.L2.SG.Pf.RegroupPf.nlam_srat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:03:13.372145+00:00
-- url     : https://prove2.me/theorems/2e9a29d0-a8d7-5a94-bc2b-e5fda408527f
-- title:
--   Regroup Pf: nlam srat
-- statement:
--   The Regroup Pf construction uses the nlam srat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfOrbitAlg.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPfOrbitAlg.lean#L54-L61

import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_42.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfOrbitAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}

theorem Formalism.L2.SG.Pf.RegroupPf.nlam_srat (w : D.what₂.Word) (Λ : Submodule (𝓞 D.host.E) (VS D).V) {x : X.B.I.GA}
    {n : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x n) (hn : n ∈ NLam Λ (lf D (X.Fu w))) :
    x ∈ Srat X w := by sorry
