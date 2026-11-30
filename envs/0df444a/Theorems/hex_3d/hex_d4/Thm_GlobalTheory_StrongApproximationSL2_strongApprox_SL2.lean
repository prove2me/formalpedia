-- Prove2me | Theorems.hex_3d.hex_d4.Thm_GlobalTheory_StrongApproximationSL2_strongApprox_SL2
-- name    : GlobalTheory.StrongApproximationSL2.strongApprox_SL2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:11:58.436136+00:00
-- url     : https://prove2.me/theorems/3dd4edf3-5598-5993-8f73-128ddffc5c1e
-- title:
--   Strong Approximation SL2: strong Approx SL2
-- statement:
--   The Strong Approximation SL2 construction uses the strong Approx SL2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationSL2Adeles.lean#L121-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationSL2Adeles.lean#L121-L133

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_b8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveStrongApproximationAvoidingFinsetStatement
import Definitions.hex_6f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthogonalIdempotentsAdeleUnitCombinationStatement
import Definitions.hex_11.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSL2Adeles
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
open GlobalTheory GlobalTheory.StrongApproximationSL2

theorem GlobalTheory.StrongApproximationSL2.strongApprox_SL2 : ∀ (F : Type) [Field F] [NumberField F], ∀ (S₁ : Finset (InfinitePlace F)) (S₂ : Finset (HeightOneSpectrum (𝓞 F))) (ε : AF F), IsPlacesIdem S₁ S₂ ε → (S₁.Nonempty ∨ S₂.Nonempty) → ∀ g : Matrix (Fin 2) (Fin 2) (AF F), g.det = 1 → g ∈ closure {x : Matrix (Fin 2) (Fin 2) (AF F) | ∃ γ : Matrix (Fin 2) (Fin 2) F, γ.det = 1 ∧ ∃ h : Matrix (Fin 2) (Fin 2) (AF F), h.det = 1 ∧ ε • (h - 1) = h - 1 ∧ x = γ.map (algebraMap F (AF F)) * h} := by sorry
