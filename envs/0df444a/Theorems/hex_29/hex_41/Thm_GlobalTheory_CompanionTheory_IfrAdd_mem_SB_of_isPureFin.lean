-- Prove2me | Theorems.hex_29.hex_41.Thm_GlobalTheory_CompanionTheory_IfrAdd_mem_SB_of_isPureFin
-- name    : GlobalTheory.CompanionTheory.IfrAdd.mem_SB_of_isPureFin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:23:28.173176+00:00
-- url     : https://prove2.me/theorems/29412dee-09f1-5e67-8bbb-e9eb30d3080b
-- title:
--   Ifr Add: mem SB of is Pure Fin
-- statement:
--   The Ifr Add construction uses the mem SB of is Pure Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemSchwartzAOfIsMonoFock.lean#L185-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemSchwartzAOfIsMonoFock.lean#L185-L195

import Mathlib
import Definitions.hex_3c.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_DictKAOfParts
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_56.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvSubtypeSum
import Definitions.hex_13.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOfTsumEnormLtTop
import Definitions.hex_04.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperateMultiplierPreservesSchwartz
import Definitions.hex_2d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionSchwartzBruhat
import Definitions.hex_a9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianIsSchwartzFunction
import Definitions.hex_f0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealParOfIsCharAF
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ArchimedeanParametersAddCharUnique
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompact
import Definitions.hex_48.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaConvergenceOfSiegelSet
import Definitions.hex_e5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitary
import Definitions.hex_dc.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemSchwartzAOfIsMonoFock
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IfrAdd
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.IfrAdd.mem_SB_of_isPureFin {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {d M n : ℕ}
    (b : Module.Basis (Fin d) F E) {Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ}
    {Φv : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ}
    (h : IsPureFin b Φf Φv) : Φf ∈ GlobalTheory.WeilM.SB (Fin n → Fin M → Af F ⊗[F] E) := by sorry
