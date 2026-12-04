-- Prove2me | Theorems.hex_26.hex_d4.Thm_UpperTheory_V_TR_Cen_rt_Eop
-- name    : UpperTheory.V.TR.Cen.rt_Eop
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:57:11.341637+00:00
-- url     : https://prove2.me/theorems/26d494b1-4bef-5105-ae5b-443d8029d520
-- title:
--   Cen: rt Eop
-- statement:
--   The Cen construction uses the rt Eop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CapCentral.lean#L73-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CapCentral.lean#L73-L98

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Theorems.hex_52.hex_a3.Thm_GlobalTheory_CapAdInv_rt_Eop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
open UpperTheory UpperTheory.V UpperTheory.V.TR UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}

theorem UpperTheory.V.TR.Cen.rt_Eop (y : GL (Fin a) (Rinf E)) (τ : InfinitePlace E) (i j : Fin a) :
    rt E a (infGL E a y) * Eop τ i j =
      (∑ k, ∑ l, (((y.val k i τ : ℝ) : ℂ) * (((y⁻¹).val j l τ : ℝ) : ℂ)) • Eop τ k l) * rt E a (infGL E a y) := by sorry
