-- Prove2me | Theorems.hex_23.hex_05.Thm_UpperTheory_V_WeylC_IsReg_diff
-- name    : UpperTheory.V.WeylC.IsReg.diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:44:58.975486+00:00
-- url     : https://prove2.me/theorems/2305518a-afdd-5890-a009-8492fd46f25f
-- title:
--   Is Reg: diff
-- statement:
--   The Is Reg construction uses the diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/WeylCharacterRegularity/IsRegConj.lean#L15-L17

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_36.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_IsRegConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh Topology
open UpperTheory UpperTheory.V UpperTheory.V.WeylC
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.WeylC.IsReg.diff {ι κ : Type} {M : GL (Fin a) (Cinf E) → Matrix ι κ ℂ} (h : IsReg M) (i : ι) (j : κ) :
    HasFDerivAt (extGL fun y => M y i j) (fderiv ℝ (extGL fun y => M y i j) (oneL E a)) (oneL E a) := by sorry
