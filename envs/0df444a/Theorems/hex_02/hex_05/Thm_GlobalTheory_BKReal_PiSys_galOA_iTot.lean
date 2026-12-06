-- Prove2me | Theorems.hex_02.hex_05.Thm_GlobalTheory_BKReal_PiSys_galOA_iTot
-- name    : GlobalTheory.BKReal.PiSys.galOA_iTot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:56:54.455781+00:00
-- url     : https://prove2.me/theorems/02057079-8227-566e-97d5-e58a478570e3
-- title:
--   Pi Sys: gal OA i Tot
-- statement:
--   The Pi Sys construction uses the gal OA i Tot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsGenIsUnitSub.lean#L491-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsGenIsUnitSub.lean#L491-L494

import Mathlib
import Definitions.hex_dd.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesVecReduceModUMulVec
import Definitions.hex_fc.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUltrametricDistFinExt
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAdicCompleteOfPowLe
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
open GlobalTheory.BKReal.PiSys
variable {e : ℕ} (ϖ : PiSys l e) (O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
variable {O}
variable [NeZero e]

theorem GlobalTheory.BKReal.PiSys.galOA_iTot {g : GQ l} (hg : g ∈ ϖ.GfieldInf a) (f : ZMod a → A O K) :
    galOA O g (ϖ.iTot t K f) = ϖ.iTot t K f := by sorry
