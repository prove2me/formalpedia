-- Prove2me | Theorems.hex_0e.hex_25.Thm_GlobalTheory_Ord2_Rec_norm_le_iff_crd_eq_zero
-- name    : GlobalTheory.Ord2.Rec.norm_le_iff_crd_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:10:55.265516+00:00
-- url     : https://prove2.me/theorems/0e2519c7-6d2d-5ea1-a034-cc527e20f7a1
-- title:
--   Rec: norm le iff crd eq zero
-- statement:
--   The Rec construction uses the norm le iff crd eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L149-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L149-L180

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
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
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] {c : Coef l}

theorem GlobalTheory.Ord2.Rec.norm_le_iff_crd_eq_zero {n : ℕ} {x : Qbar l} (hx : x ∈ c.O) :
    ‖x‖ ≤ ‖((l : ℕ) : Qbar l) ^ n‖ ↔ ∀ i, crd c n i x = 0 := by sorry
