-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CtS.ctSat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:46.950485+00:00
-- url     : https://prove2.me/submissions/27db7ba5-c896-43e8-af76-1e8d3752554a

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_37.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIndicatorFormulaStatement
import Definitions.hex_54.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOrderBoundedHeckeSupportStatement
import Definitions.hex_a5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIntegralIffStatement
import Definitions.hex_65.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockInverseIntegralIffStatement
import Definitions.hex_1d.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetOrderAddStatement
import Definitions.hex_e6.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermHeckeFormulaStatement
import Definitions.hex_96.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIndicatorIntegralIndexStatement
import Definitions.hex_71.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIndexEqDiagonalStatement
import Definitions.hex_69.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalLatticeIndexPowStatement
import Definitions.hex_20.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterBlockValueStatement
import Definitions.hex_a4.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusHalfBlockValueStatement
import Definitions.hex_2f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeVectorLinearCombinationStatement
import Definitions.hex_d0.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SatakeEigenvaluePairDecompositionStatement
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_aa.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintZero
import Theorems.hex_fe.hex_c2.Thm_GlobalTheory_CompanionTheory_CtS_ct_eq
import Theorems.hex_40.hex_53.Thm_GlobalTheory_CompanionTheory_CtS_mem_pairs
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_T_hecke_vector_linear_combination
import Theorems.hex_50.hex_0b.Thm_GlobalTheory_T_satake_eigenvalue_pair_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS
namespace GlobalTheory.CompanionTheory.CtS
theorem _root_.solution : CtSat := by
  intro E _ _ _ n a b h w ν c V _ _ ρ x Ba Bb hw hν hs ϖ hϖ k hk
  subst hν
  have hF : ctT h w (GlobalTheory.SmGL.unrChar (w.adicCompletion E) c) ϖ k = fun m =>
      ∑ p ∈ pairs a b k, coef (qV E w) c a b p.1 p.2 * (Tj ℂ a (Ov E w) ϖ p.1 m.1 * Tj ℂ b (Ov E w) ϖ p.2 m.2) :=
    funext fun m => ct_eq E n a b h w c ϖ hw hϖ k hk m
  rw [hF, GlobalTheory.T.hecke_vector_linear_combination E a b w ϖ hϖ, GlobalTheory.T.satake_eigenvalue_pair_decomposition _ n a b c Ba Bb (qV_ne_zero w) h hs.2.1 hs.2.2.1 k hk, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨-, hi, hj⟩ : p.1 + p.2 = k ∧ p.1 ≤ a ∧ p.2 ≤ b := by
    exact mem_pairs.1 hp
  rw [hs.2.2.2 ϖ hϖ p.1 hi p.2 hj, smul_smul]
end GlobalTheory.CompanionTheory.CtS
