-- Prove2me | Theorems.hex_19.hex_1f.Thm_GlobalTheory_NfEx_exists_nf
-- name    : GlobalTheory.NfEx.exists_nf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:12:18.471325+00:00
-- url     : https://prove2.me/theorems/191f25a4-6301-598d-98fc-8ec61c4e0470
-- title:
--   Nf Ex: exists nf
-- statement:
--   The Nf Ex construction uses the exists nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNf.lean#L43-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNf.lean#L43-L118

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_e1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoefficientRingFiniteExtensionPadicStatement
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsExtra
import Definitions.hex_f8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUpperTriangularConjIntegralCompactStatement
import Definitions.hex_18.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedOfLevelAwayInertiaCharactersStatement
import Definitions.hex_53.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterPowPredEqOneOfKillsPrimeRootsStatement
import Definitions.hex_c2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleRestrictionOfIsoStatement
import Definitions.hex_9d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNf
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.NfEx

theorem GlobalTheory.NfEx.exists_nf : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ι : Qbar l ≃+* ℂ) (e : ℕ) (W : R2 Ω l), l ≠ 2 → 1 ≤ e → admitted ι e W → (∀ (A : ValuationSubring Ω) (κ : Fin 2 → ↥(Dec (F := ℚ) A) →* (Qbar l)ˣ), OverL l A → IsFlagOn W (Dec (F := ℚ) A) κ → ∃ s : ↥(Dec (F := ℚ) A), κ 0 s ≠ cycBar ℚ Ω l s) → ∃ (S : Finset Pl) (A : ValuationSubring Ω) (W' : R2 Ω l), RepIso W W' ∧ Nf e S A W' := by sorry
