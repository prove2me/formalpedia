-- Prove2me | solution 1 for Formalism.L2.Col.dimVN_lamTrue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:46.207272+00:00
-- url     : https://prove2.me/submissions/fd94e57b-b17d-423d-8adf-0ec8beecb9fb

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_4b.hex_04.Thm_Formalism_L2_Col_rankN_zero
import Theorems.hex_7c.hex_32.Thm_Formalism_L2_Col_vandN_congr
import Theorems.hex_8e.hex_dd.Thm_Formalism_L2_Col_wSeq_lamTrue
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (τ : X.Tau) :
    dimVN (wSeq (W.lamTrue u 0 τ)) (R.N 0) = dimVN (hcSeq W u τ) R.k := by
  have key : ∀ (x : ℕ → ℝ) (N : ℕ), N = R.k → (∀ i, i < R.k → x i = hcSeq W u τ i - ((R.k : ℝ) - 1) / 2) →
      dimVN x N = dimVN (hcSeq W u τ) R.k := by
    intro x N hN hx
    subst hN
    unfold dimVN
    rw [vandN_congr (y := hcSeq W u τ) fun i j hi hj => by rw [hx i hi, hx j hj]; ring]
  exact key _ _ (rankN_zero R) fun i hi => wSeq_lamTrue W u τ hi
end Formalism.L2.Col
