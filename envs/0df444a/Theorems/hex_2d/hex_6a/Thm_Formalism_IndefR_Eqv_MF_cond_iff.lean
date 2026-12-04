-- Prove2me | Theorems.hex_2d.hex_6a.Thm_Formalism_IndefR_Eqv_MF_cond_iff
-- name    : Formalism.IndefR.Eqv.MF.cond_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:30:31.828034+00:00
-- url     : https://prove2.me/theorems/2d6a83db-8297-50be-b0a7-57e7a8a4a400
-- title:
--   MF: cond iff
-- statement:
--   The MF construction uses the cond iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasFr.lean#L149-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasFr.lean#L149-L198

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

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
variable {D : D7} {V : HSp D}
set_option quotPrecheck false in
local notation "ρv" v => (Formalism.L2.Host.tauPl D).symm v

theorem Formalism.IndefR.Eqv.MF.cond_iff (F : FrA V) (x : (UI.instV (toFrames F)).GA) (v : InfinitePlace D.host.F)
    (B : Set (UpqT (V.sig (tauE D (ρv v))).1 (V.sig (tauE D (ρv v))).2)) :
    (∃ b ∈ B, UpqT.mat b * F.A (ρv v) =
      F.A (ρv v) * infMat D.sp.cm.sig V.gram (thetaC D (ρv v)) (UI.brg (toFrames F) x)) ↔
      x.1 v ∈ phiR F v '' B := by sorry
