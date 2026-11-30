-- Prove2me | Theorems.hex_36.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitTp_proof_a3c0c2cc2a86
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitTp_proof_a3c0c2cc2a86
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:06:07.465128+00:00
-- url     : https://prove2.me/theorems/365dd923-8199-53d2-8cc5-e321a46a266e
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Tp proof a3c0c2cc2a86: P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Tp proof a3c0c2cc2a86
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Tp proof a3c0c2cc2a86 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Stokes Limit Tp proof a3c0c2cc2a86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitTp.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PStokesLimitTp.lean#L36-L56

import Mathlib
import Definitions.hex_0b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPtsMonoSemipos
import Definitions.hex_38.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpIntegrandLimit
import Definitions.hex_fc.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRegAboveWeight
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTp
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitTp_proof_a3c0c2cc2a86 (hLim : TpIntegrandLimit.Statement) (hAbove : RegAboveWeight.Statement)
    (hU : TpCuspIntegrable.Statement) (hConv : PtsBddConv.Statement) (hMono : PtsMonoSemipos.Statement) :
    StokesLimitTp.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«StokesLimitTp».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesLimitTp_proof_a3c0c2cc2a86
