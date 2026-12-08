-- Prove2me | solution 3 for GlobalTheory.LiftOther.map_inv_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:55.395759+00:00
-- url     : https://prove2.me/submissions/6d4dc647-7da1-496d-8a79-a9cc78222f89

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSplitPlaceEqFixedTypePrimePlace
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagUniformiserConjTransposeInvMemUpperParahoric
import Definitions.hex_b0.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoPreservesValuation
import Definitions.hex_34.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceComponentUnitaryAdelicDeterminedStatement
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSubgroupOfTrivOutsideOfLocalPointsStatement
import Definitions.hex_02.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockLiftIdentityMemUnipotentLevelCharacterOneStatement
import Definitions.hex_66.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftThroughCompletionIso
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.PendOf
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LiftOther
theorem solution {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L)))
    (x : GAf L n) : ((x⁻¹).1 : Matrix (Fin n) (Fin n) (AL L)).map (compAt L v) * (x.1 : Matrix (Fin n) (Fin n) (AL L)).map (compAt L v) = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold map; try unfold compAt; first | rfl | simp_all | ring | omega | grind | aesop)
