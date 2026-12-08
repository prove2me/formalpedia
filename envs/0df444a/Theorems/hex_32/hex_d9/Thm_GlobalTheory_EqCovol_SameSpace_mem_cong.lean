-- Prove2me | Theorems.hex_32.hex_d9.Thm_GlobalTheory_EqCovol_SameSpace_mem_cong
-- name    : GlobalTheory.EqCovol.SameSpace.mem_cong
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:23:12.830072+00:00
-- url     : https://prove2.me/theorems/32d9fae5-432c-554c-8414-3fafb35ef5ff
-- title:
--   Same Space: mem cong
-- statement:
--   The Same Space construction uses the mem cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeEqSelfDualLatticesSameHermitianSpace.lean#L92-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumeEqSelfDualLatticesSameHermitianSpace.lean#L92-L93

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAdelicMatrix
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_e4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjIsometryFlagDomainGroupNeZero
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Definitions.hex_61.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexComapPairOfDenseImage
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSelfDualTraceFormStatement
import Definitions.hex_fd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcmStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceDetEqOneOfThreeLeStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagDomainDataOfFiniteIndexSubgroupStatement
import Definitions.hex_4e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjEqOfPowEqStatement
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpace
import Theorems.hex_dd.hex_b4.Thm_GlobalTheory_CubeLift_mem_cong
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox GlobalTheory.AdLat
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.SameSpace
variable {R : Type} [CommRing R] {n : ℕ} {σ : R →+* R} {G : Matrix (Fin n) (Fin n) R}

theorem GlobalTheory.EqCovol.SameSpace.mem_cong {H : AddSubgroup (Fin n → R)} {M : ℕ} {k : GL (Fin n) R} : k ∈ cong σ G H M ↔
    IsU σ G k.1 ∧ k.1.det = 1 ∧ (k⁻¹).1 ∈ stab H ∧ ∃ B ∈ stab H, k.1 = 1 + (M : R) • B := by sorry
