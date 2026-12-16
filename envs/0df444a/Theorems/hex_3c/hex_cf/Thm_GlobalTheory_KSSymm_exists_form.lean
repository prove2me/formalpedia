-- Prove2me | Theorems.hex_3c.hex_cf.Thm_GlobalTheory_KSSymm_exists_form
-- name    : GlobalTheory.KSSymm.exists_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:23.287315+00:00
-- url     : https://prove2.me/theorems/3ccf8be3-048e-5625-af83-27c28ee85fb4
-- title:
--   KSSymm: exists form
-- statement:
--   The KSSymm construction uses the exists form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCoprime.lean#L73-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCoprime.lean#L73-L111

import Mathlib
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealGeneratedPrimeToL
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomIdPow
import Definitions.hex_f7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCoprime
import Theorems.hex_d0.hex_b7.Thm_GlobalTheory_AnArc_exists_form
import Theorems.hex_e5.hex_41.Thm_GlobalTheory_ArcIdentity_exists_form
import Theorems.hex_b6.hex_36.Thm_GlobalTheory_CM_SelfDualDatum_exists_form
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_PeriodPoint_exists_form
import Theorems.hex_19.hex_7b.Thm_GlobalTheory_PowerAdjoint_exists_form
import Theorems.hex_b8.hex_52.Thm_GlobalTheory_PullbackValuation_exists_form
import Theorems.hex_bb.hex_88.Thm_GlobalTheory_SharpObj_exists_form
import Theorems.hex_e4.hex_51.Thm_GlobalTheory_ThetaComplement_exists_form
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_ZH_PerpTorus_exists_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField TensorProduct GlobalTheory.RealMult
open GlobalTheory GlobalTheory.KSSymm

theorem GlobalTheory.KSSymm.exists_form (F : Type) [Field F] [NumberField F] (l : ℕ) [Fact l.Prime] :
    ∃ (n : ℕ) (τ : 𝓞 F →ₗ[ℤ] ℤ) (t : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → 𝓞 F), n.Coprime l ∧
      (∀ i x, τ (t i * x) = n * (RingOfIntegers.basis F).repr x i) ∧ ∀ y, (∀ x, τ (y * x) = 0) → y = 0 := by sorry
