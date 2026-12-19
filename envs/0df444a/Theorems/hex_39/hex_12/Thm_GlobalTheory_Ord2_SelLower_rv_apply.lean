-- Prove2me | Theorems.hex_39.hex_12.Thm_GlobalTheory_Ord2_SelLower_rv_apply
-- name    : GlobalTheory.Ord2.SelLower.rv_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:01:33.977216+00:00
-- url     : https://prove2.me/theorems/3912cf73-8f5f-5b8f-91a3-0fc4dcb22b56
-- title:
--   Sel Lower: rv apply
-- statement:
--   The Sel Lower construction uses the rv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerModPrimePowInjectsResidualSelmer.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerModPrimePowInjectsResidualSelmer.lean#L19-L21

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_19.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoboundaryInertiaIndependent
import Definitions.hex_f0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerModPrimePowInjectsResidualSelmer
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelLower
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.SelLower.rv_apply {c : Coef l} {n : ℕ} {v : Fin 2 → Qbar l} (hv : ∀ i, v i ∈ c.O) (i : Fin 2) :
    rv c n v i = red c n ⟨v i, hv i⟩ := by sorry
