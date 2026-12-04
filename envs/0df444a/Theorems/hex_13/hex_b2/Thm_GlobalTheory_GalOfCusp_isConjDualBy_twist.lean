-- Prove2me | Theorems.hex_13.hex_b2.Thm_GlobalTheory_GalOfCusp_isConjDualBy_twist
-- name    : GlobalTheory.GalOfCusp.isConjDualBy_twist
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:35:35.47063+00:00
-- url     : https://prove2.me/theorems/13b2756f-38a7-5756-b7d2-1806109ede24
-- title:
--   Gal Of Cusp: is Conj Dual By twist
-- statement:
--   The Gal Of Cusp construction uses the is Conj Dual By twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ContinuousAdeleNorm.lean#L137-L145

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryHeckeBaseChange
open scoped TensorProduct Topology HeckeCharacterZeroLocus.ThmBIn
open GlobalTheory GlobalTheory.GalOfCusp
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable {E} {a : ℕ}

theorem GlobalTheory.GalOfCusp.isConjDualBy_twist {π : CuspSub E a} (h : π.IsCsd) {ξ ψ : HChar E}
    (hξ : ∀ o : Op E a, opMul ξ (thetaOp o) = opMul (ξ * ψ⁻¹) o ∧ opAdd ξ (thetaOp o) = opAdd (ξ * ψ⁻¹) o) :
    IsConjDualBy (π.twist ξ) ψ := by sorry
