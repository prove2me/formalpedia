-- Prove2me | Theorems.hex_28.hex_89.Thm_GlobalTheory_FinGL_LeviWh_heckeIdem_of_mem
-- name    : GlobalTheory.FinGL.LeviWh.heckeIdem_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:14:05.962781+00:00
-- url     : https://prove2.me/theorems/2889d2ff-fdc2-5632-86e0-b2cd82b163ad
-- title:
--   Levi Wh: hecke Idem of mem
-- statement:
--   The Levi Wh construction uses the hecke Idem of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCommOfIrreducibleMultiplicityLeOne.lean#L39-L48

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_62.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.LeviWh
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {H : Type} [Group H] (U : Subgroup H) [Fintype U] (χ : H → ℂ)

theorem GlobalTheory.FinGL.LeviWh.heckeIdem_of_mem (hm : ∀ x ∈ U, ∀ y ∈ U, χ (x * y) = χ x * χ y) (h1 : χ 1 = 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V) (v : V)
    (hv : v ∈ eig τ (U : Set H) χ) : heckeIdem U χ τ v = v := by sorry
