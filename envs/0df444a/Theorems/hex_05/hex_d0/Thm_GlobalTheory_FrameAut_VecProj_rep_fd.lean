-- Prove2me | Theorems.hex_05.hex_d0.Thm_GlobalTheory_FrameAut_VecProj_rep_fd
-- name    : GlobalTheory.FrameAut.VecProj.rep_fd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:13:01.282658+00:00
-- url     : https://prove2.me/theorems/05d0315d-7976-5621-89d5-05d793989cd8
-- title:
--   Vec Proj: rep fd
-- statement:
--   The Vec Proj construction uses the rep fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepDualPairing.lean#L119-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepDualPairing.lean#L119-L130

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_88.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleEquivariantProjection
import Definitions.hex_d5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteUnitaryFinitePointsExistsOpenCompactStatement
import Definitions.hex_d4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalVectorValuedDefiniteUnitaryFormStatement
import Definitions.hex_9a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutRepUSpanValues
import Definitions.hex_88.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairing
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.FrameAut GlobalTheory.FrameAut.VecProj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

theorem GlobalTheory.FrameAut.VecProj.rep_fd (ρ : Representation ℂ (infU E n) S) (K : Subgroup (finU E n)) (hK : IsOpen (K : Set (finU E n))) :
    FiniteDimensional ℂ (GlobalTheory.PRep.fixed (rep ρ) K) := by sorry
