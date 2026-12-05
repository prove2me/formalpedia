-- Prove2me | solution 1 for GlobalTheory.ModGrowth.ht_kapX_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:11.76435+00:00
-- url     : https://prove2.me/submissions/2ffd683d-2ff8-4bd4-a886-6a2245147230

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_77.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlkGLMem
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_6f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfiniteHeightTransposeGramUnitaryLeStatement
import Definitions.hex_20.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinprodFiniteHeightTransposeGramUnitaryLeStatement
import Definitions.hex_0e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralModerateGrowthOfBoundedKernel
import Theorems.hex_45.hex_5f.Thm_GlobalTheory_T_finprod_finiteHeight_transposeGramUnitary_le
import Theorems.hex_22.hex_19.Thm_GlobalTheory_T_infiniteHeight_transposeGramUnitary_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.ModGrowth
variable {D : D7}
theorem solution (θ : InfFam D) (hθ : IsInfFam θ) (X : HSp D) {d : ℕ} (e : Fin X.rank ≃ Fin d)
    {J : Matrix (Fin d) (Fin d) D.host.E} (hJ : J = D.host.xi0 • reindex e e X.gramᵀ) :
    ∃ C : NNReal, ∀ h : GA D X, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ht (kapX X e hJ h) ≤ C * GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.height θ X h := by
  obtain ⟨C₁, h₁⟩ := GlobalTheory.T.infiniteHeight_transposeGramUnitary_le D θ hθ X e hJ
  obtain ⟨C₂, h₂⟩ := GlobalTheory.T.finprod_finiteHeight_transposeGramUnitary_le D X e hJ
  refine ⟨C₁ * C₂, fun h => ?_⟩
  show (∏ w, GlobalTheory.AdelicU.htInf D.host.F w (Formalism.UG.bc (GlobalTheory.AdelicU.compInf D.host.F D.host.E w) (kapX X e hJ h).1)) *
      ∏ᶠ v, GlobalTheory.AdelicU.htFin D.host.F v (Formalism.UG.bc (GlobalTheory.AdelicU.compFin D.host.F D.host.E v) (kapX X e hJ h).1) ≤
    C₁ * C₂ * ((∏ τ, GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.infHt θ X τ h) * ∏ᶠ v, GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finHt X v h)
  calc _ ≤ (C₁ * ∏ τ, GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.infHt θ X τ h) * (C₂ * ∏ᶠ v, GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies.finHt X v h) :=
        mul_le_mul' (h₁ h) (h₂ h)
    _ = _ := by ring
