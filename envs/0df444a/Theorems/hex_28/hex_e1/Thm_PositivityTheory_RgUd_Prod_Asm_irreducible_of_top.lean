-- Prove2me | Theorems.hex_28.hex_e1.Thm_PositivityTheory_RgUd_Prod_Asm_irreducible_of_top
-- name    : PositivityTheory.RgUd.Prod.Asm.irreducible_of_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:03:24.493146+00:00
-- url     : https://prove2.me/theorems/28e1c589-1178-52c3-a36a-aa26863fcea8
-- title:
--   Asm: irreducible of top
-- statement:
--   The Asm construction uses the irreducible of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean#L183-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CentralProducts/UnitarisableHypotheses/NormEqOneOfUnitarisable.lean#L183-L217

import Mathlib
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Definitions.hex_21.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IrrSub
import Definitions.hex_fd.hex_9e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AddChar
import Definitions.hex_8c.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_IrrAdm
import Definitions.hex_87.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_AdmissibleParabolicInduction_AdmProd
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
import Definitions.hex_bc.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_IsIrreducibleIffFinrank
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_9d.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasisStatement
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_03.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_NormEqOneOfUnitarisable
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_5c.hex_cd.Thm_GlobalTheory_NormSum_Pair_eqv
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_ce.hex_af.Thm_PositivityTheory_PfBern_Assembly_eq_bot_or_eq_top_of_equiv_twist
import Theorems.hex_aa.hex_92.Thm_PositivityTheory_PfBern_Assembly_isSmooth_sub
import Theorems.hex_e6.hex_b9.Thm_PositivityTheory_PfBern_Assembly_range_ne_bot_ne_top
import Theorems.hex_40.hex_6c.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_left
import Theorems.hex_9e.hex_fe.Thm_PositivityTheory_PfBern_Assembly_subProj_subIncl_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
open PositivityTheory.PfBern.Assembly (subIncl subProj subProj_subIncl_left subProj_subIncl_right isSmooth_sub
  eq_bot_or_eq_top_of_equiv_twist range_ne_bot_ne_top)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.RgUd.Prod.Asm.irreducible_of_top (ψ : AddChar k Circle) {N n h : ℕ} (X : GRep k N) (e : N = n + h) [Nontrivial X.V]
    (hcompl : ∀ S : Subrepresentation X.ρ, ∃ T : Subrepresentation X.ρ, IsCompl S.toSubmodule T.toSubmodule)
    (hdepth : ∀ S : Subrepresentation X.ρ, S ≠ ⊥ → ND ψ (subG S) h)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ (GL (Fin n) k) Z) (hτ : τ.IsIrreducible)
    (χ : GL (Fin n) k →* ℂˣ) (eqv : (derivB ψ h (X.cast e)).ρ.Equiv (twist τ χ)) : X.ρ.IsIrreducible := by sorry
