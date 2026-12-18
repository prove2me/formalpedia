-- Prove2me | Theorems.hex_3b.hex_ba.Thm_P2M_GlobalTheory_ChainPts_Examples__smulA_mul_7f49aaf1484b
-- name    : P2M_GlobalTheory_ChainPts_Examples__smulA_mul_7f49aaf1484b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:32.693483+00:00
-- url     : https://prove2.me/theorems/3bba01aa-34e4-5c94-b176-d50e4ec94c72
-- title:
--   P2 M Global Theory Chain Pts Examples  smul A mul 7f49aaf1484b: P2 M Global Theory Chain Pts Examples  smul A mul 7f49aaf1484b
-- statement:
--   The P2 M Global Theory Chain Pts Examples  smul A mul 7f49aaf1484b construction uses the P2 M Global Theory Chain Pts Examples  smul A mul 7f49aaf1484b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBaseEqChain.lean#L166-L169

import Mathlib
import Definitions.hex_63.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GrNormCompCast
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Definitions.hex_76.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrPowEqPrime
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
open GlobalTheory.ChainPts.Examples₂
open GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Λ : Type} [CommRing Λ] (χ : Λ →+* ℤ)

theorem P2M_GlobalTheory_ChainPts_Examples__smulA_mul_7f49aaf1484b (a b : O) : smulA (sA χ O) (cst O a) ≫ smulA (sA χ O) (cst O b) = smulA (sA χ O) (cst O (b * a)) := by sorry

alias «GlobalTheory».«ChainPts».«Examples₂».«smulA_mul» := P2M_GlobalTheory_ChainPts_Examples__smulA_mul_7f49aaf1484b
