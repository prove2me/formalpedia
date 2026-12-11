-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RkCoef.integral_right_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T05:00:51.255059+00:00
-- url     : https://prove2.me/submissions/0d58b1e8-9c67-4285-b839-18ce93f3e403

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_ed.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierCoefficientConjugation
import Definitions.hex_e7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDiagonalNormalForm
import Definitions.hex_c9.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankDirectSumHermitianLt
import Definitions.hex_9f.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactor
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionLeftInvariantRationalParabolic
import Definitions.hex_07.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvariance
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResEtaOfIsWeilSch
import Definitions.hex_97.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendByZeroHermitianVal
import Theorems.hex_2d.hex_45.Thm_GlobalTheory_CompanionTheory_RkCoef_map_right_rat
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_34.hex_21.Thm_GlobalTheory_TauLat_integral_map
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_TowerResNonzero_lattice_ratMx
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L GlobalTheory.CompanionTheory.PcFc GlobalTheory.CompanionTheory.FourierN
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RkCoef
variable {D : D7} {a b c n r t : ℕ}
namespace GlobalTheory.CompanionTheory.RkCoef
theorem _root_.solution {μ₁ : Measure (Mx D t n)} (h : ∃ 𝓕, IsCovolOne (ratMx D t n) μ₁ 𝓕) (a : GL (Fin n) D.host.E)
    (f : Mx D t n → ℂ) : ∫ x, f (mm x (rat a.1)) ∂μ₁ = ∫ x, f x ∂μ₁ := by
  haveI : BorelSpace (Mx D t n) := ⟨rfl⟩
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.TowerResNonzero.lattice_ratMx D t n
  have hemb : MeasurableEmbedding (rightT (D := D) t a) := (rightT t a).toHomeomorph.measurableEmbedding
  conv_rhs => rw [← map_right_rat h a]
  rw [hemb.integral_map]
  rfl
end GlobalTheory.CompanionTheory.RkCoef
