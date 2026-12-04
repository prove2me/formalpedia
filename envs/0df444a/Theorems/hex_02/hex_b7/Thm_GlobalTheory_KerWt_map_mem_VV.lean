-- Prove2me | Theorems.hex_02.hex_b7.Thm_GlobalTheory_KerWt_map_mem_VV
-- name    : GlobalTheory.KerWt.map_mem_VV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:03:09.880156+00:00
-- url     : https://prove2.me/theorems/02b7ae2b-b3f6-5996-ad4e-89fca07f082a
-- title:
--   Ker Wt: map mem VV
-- statement:
--   The Ker Wt construction uses the map mem VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionUnfolded.lean#L1093-L1107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaDistributionUnfolded.lean#L1093-L1107

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ee.hex_32.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_DualWeylPoint
import Definitions.hex_79.hex_7f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TensorBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ac.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ProdFinEqProdCastLE
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionUnfolded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KerWt
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Th1.H
open MvPolynomial

theorem GlobalTheory.KerWt.map_mem_VV {K L : Type} [Field K] [Field L] {ι : Type} [Fintype ι] {n : ℕ} (σ : K →+* L) (lam : ι → DomWeight n) (F : DIV.Pol K ι n)
    (hF : F ∈ DIV.VV K lam) : MvPolynomial.map σ F ∈ DIV.VV L lam := by sorry
