-- Prove2me | Theorems.hex_3b.hex_bf.Thm_GlobalTheory_Ord2_Rec_norm_algebraMap_padicInt_le_one
-- name    : GlobalTheory.Ord2.Rec.norm_algebraMap_padicInt_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T10:52:57.107215+00:00
-- url     : https://prove2.me/theorems/3bbfe1a4-e4f4-5570-91e2-6aaf61a6a333
-- title:
--   Rec: norm algebra Map padic Int le one
-- statement:
--   The Rec construction uses the norm algebra Map padic Int le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L72-L74

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.Ord2.Rec.norm_algebraMap_padicInt_le_one (r : ℤ_[l]) : ‖algebraMap ℤ_[l] (Qbar l) r‖ ≤ 1 := by sorry
