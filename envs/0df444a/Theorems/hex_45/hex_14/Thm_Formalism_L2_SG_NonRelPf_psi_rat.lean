-- Prove2me | Theorems.hex_45.hex_14.Thm_Formalism_L2_SG_NonRelPf_psi_rat
-- name    : Formalism.L2.SG.NonRelPf.psi_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:08.194664+00:00
-- url     : https://prove2.me/theorems/45149593-225b-547a-9b46-3c533152e5f4
-- title:
--   Non Rel Pf: psi rat
-- statement:
--   The Non Rel Pf construction uses the psi rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/NonRelCharCHolds.lean#L75-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/NonRelCharCHolds.lean#L75-L90

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Definitions.hex_d5.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_NonRelCharCHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.Level
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.NonRelPf.psi_rat (w : D.what₂.Word) {x : X.B.I.GA} {m : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hx : RatLink X x m) :
    X.psiInfU w x.1 = ∏ v, Complex.exp (2 * Real.pi * Complex.I *
      ((∑ a : Fin D.R.rS, (Φ X v ((VS D).hT (X.fY a) (m (nxt X.eX (X.zu w) a))) +
        star (Φ X v ((VS D).hT (X.fY a) (m (nxt X.eX (X.zu w) a)))))) / (X.B.g : ℂ))) := by sorry
