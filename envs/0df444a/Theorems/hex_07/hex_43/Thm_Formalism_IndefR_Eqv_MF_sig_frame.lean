-- Prove2me | Theorems.hex_07.hex_43.Thm_Formalism_IndefR_Eqv_MF_sig_frame
-- name    : Formalism.IndefR.Eqv.MF.sig_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:19:15.397945+00:00
-- url     : https://prove2.me/theorems/07438042-55e3-5eb1-9b2f-2998a8263bd2
-- title:
--   MF: sig frame
-- statement:
--   The MF construction uses the sig frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasFr.lean#L25-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasFr.lean#L25-L40

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.MF
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p q n : ℕ}

theorem Formalism.IndefR.Eqv.MF.sig_frame (M : Matrix (Fin n) (Fin n) ℂ) (h : Formalism.UG.HasSignature M p q) :
    ∃ (e : Fin n ≃ Fin p ⊕ Fin q) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P.det ∧
      Pᴴ * M * P = Formalism.REAL.Jm (fun i => (e i).isLeft) := by sorry
