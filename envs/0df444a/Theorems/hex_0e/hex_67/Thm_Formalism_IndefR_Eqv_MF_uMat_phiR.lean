-- Prove2me | Theorems.hex_0e.hex_67.Thm_Formalism_IndefR_Eqv_MF_uMat_phiR
-- name    : Formalism.IndefR.Eqv.MF.uMat_phiR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:19:17.742984+00:00
-- url     : https://prove2.me/theorems/0e672b57-6efc-5029-a910-b8b2ed512d05
-- title:
--   MF: u Mat phi R
-- statement:
--   The MF construction uses the u Mat phi R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasFr.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/MeasFr.lean#L143-L147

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

theorem Formalism.IndefR.Eqv.MF.uMat_phiR (F : FrA V) (v : InfinitePlace D.host.F)
    (b : UpqT (V.sig (tauE D (ρv v))).1 (V.sig (tauE D (ρv v))).2) :
    (uMat (phiR F v b) : Matrix (Fin V.rank) (Fin V.rank) ℂ) = (UpqT.mat b).submatrix (F.e (ρv v)) (F.e (ρv v)) := by sorry
