-- Prove2me | Theorems.hex_28.hex_a1.Thm_GlobalTheory_signs_pos_of_frame_gram_posdef
-- name    : GlobalTheory.signs_pos_of_frame_gram_posdef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:24:13.156951+00:00
-- url     : https://prove2.me/theorems/28a1c70c-d0f4-51a2-ad3e-19d5b4a0e3e1
-- title:
--   Global Theory: signs pos of frame gram posdef
-- statement:
--   The Global Theory construction uses the signs pos of frame gram posdef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalDefiniteSpaceH.lean#L14-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalDefiniteSpaceH.lean#L14-L54

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_e5.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalDefiniteSpaceH
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory

theorem GlobalTheory.signs_pos_of_frame_gram_posdef {r : ℕ} (ε : Fin r → Bool) (fr G : Matrix (Fin r) (Fin r) ℂ)
    (h : fr.conjTranspose * Formalism.REAL.Jm ε * fr = G) (hs : Formalism.UG.HasSignature G r 0) :
    ∀ i, ε i = true := by sorry
