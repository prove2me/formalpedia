-- Prove2me | solution 1 for Formalism.L2.Col.finite_UniCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:26.487886+00:00
-- url     : https://prove2.me/submissions/abe1e8da-540e-4a6b-8e76-f410b38f1b71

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
import Theorems.hex_9d.hex_f4.Thm_Formalism_L2_Col_unimod_finite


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
variable (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ)
variable {E n}
variable (E n)
variable {E n}
namespace Formalism.L2.Col
theorem _root_.solution (hE : PosStar E) : Finite (UniCl E n) := by
  obtain ⟨s, hs1, hs2⟩ := unimod_finite hE n
  refine Finite.of_surjective
    (fun N : s => (Quotient.mk'' (⟨N.1, hs1 N.1 N.2⟩ : UniLat E n) : UniCl E n)) ?_
  intro c
  induction c using Quotient.inductionOn' with
  | h M =>
    obtain ⟨N, hN, g, hg, hgN⟩ := hs2 M.1 M.2.1 M.2.2
    refine ⟨⟨N, hN⟩, ?_⟩
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply]
    refine ⟨(⟨g, hg⟩ : UF E n)⁻¹, ?_⟩
    have h1 : M = (⟨g, hg⟩ : UF E n) • (⟨N, hs1 N hN⟩ : UniLat E n) := Subtype.ext hgN.symm
    rw [h1]
    exact inv_smul_smul _ _
end Formalism.L2.Col
