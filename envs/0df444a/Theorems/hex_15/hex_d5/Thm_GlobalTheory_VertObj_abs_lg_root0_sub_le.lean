-- Prove2me | Theorems.hex_15.hex_d5.Thm_GlobalTheory_VertObj_abs_lg_root0_sub_le
-- name    : GlobalTheory.VertObj.abs_lg_root0_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:20:51.767145+00:00
-- url     : https://prove2.me/theorems/15d577f1-ef16-5e12-aefd-274ce2eade46
-- title:
--   Vert Obj: abs lg root0 sub le
-- statement:
--   The Vert Obj construction uses the abs lg root0 sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjects.lean#L77-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalBoundOnObjects.lean#L77-L84

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_a0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivPredLeReal
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_da.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGreenDifferenceDeterminantLe
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_bd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExistsStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithClassFormPropertiesStatement
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormPullbackDegreeStatement
import Definitions.hex_ff.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCoversStatement
import Definitions.hex_9a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreTwistExistsStatement
import Definitions.hex_20.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormDifferenceBoundStatement
import Definitions.hex_d6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLogBoundPrimeWeightsStatement
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithFormVanishTrivialMetricStatement
import Definitions.hex_cf.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPowerStatement
import Definitions.hex_16.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOverAntitoneCombStatement
import Definitions.hex_a3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalBoundOnObjects
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
noncomputable section
open GlobalTheory GlobalTheory.VertObj

theorem GlobalTheory.VertObj.abs_lg_root0_sub_le : ∀ (D : D7) (O : Setup D) (c : O.s.Comp) (Q₀ Q : Finset ℕ), Q₀ ⊆ Q → (NumberField.discr D.host.E).natAbs.primeFactors ⊆ Q₀ → ∀ (x : DV.Rt D.what₂.Tau O.N) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (e : TrueGeo.Ext v) (y : AlgPt (O.var c)), |(O.root0 c Q x).lg v e y - (O.root0 c Q₀ x).lg v e y| ≤ (if resP v ∈ Q \ Q₀ then 1 / ((resP v : ℝ) - 1) else 0) * (-Real.log (e.w (resP v : AlgebraicClosure D.what₂.LL))) := by sorry
