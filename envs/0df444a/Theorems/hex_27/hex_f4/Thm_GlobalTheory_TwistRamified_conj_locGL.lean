-- Prove2me | Theorems.hex_27.hex_f4.Thm_GlobalTheory_TwistRamified_conj_locGL
-- name    : GlobalTheory.TwistRamified.conj_locGL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:44.298771+00:00
-- url     : https://prove2.me/theorems/27f46444-4623-5bd9-a1f4-054bb2469f1c
-- title:
--   Twist Ramified: conj loc GL
-- statement:
--   The Twist Ramified construction uses the conj loc GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTwistRamifiedCharNeSelf.lean#L118-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspidalTwistRamifiedCharNeSelf.lean#L118-L132

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_ff.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDivZpowOrd
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.TwistRamified
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.TwistRamified.conj_locGL {a : ℕ} (v : HeightOneSpectrum (𝓞 E)) (g : GL (Fin a) (Af E))
    (h : GL (Fin a) (v.adicCompletion E)) :
    g⁻¹ * locGL E a v h * g = locGL E a v ((GeneralLinearGroup.map (pLoc E v) g)⁻¹ * h *
      GeneralLinearGroup.map (pLoc E v) g) := by sorry
