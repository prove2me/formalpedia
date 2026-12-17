-- Prove2me | Theorems.hex_0d.hex_9a.Thm_P2M_GlobalTheory_FlatModel_GenericPush_eps_alg__2fc07f9ffe5a
-- name    : P2M_GlobalTheory_FlatModel_GenericPush_eps_alg__2fc07f9ffe5a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:05:19.226222+00:00
-- url     : https://prove2.me/theorems/0d9abfa6-6953-5379-aa18-288fcc681252
-- title:
--   P2 M Global Theory Flat Model Generic Push eps alg  2fc07f9ffe5a: P2 M Global Theory Flat Model Generic Push eps alg  2fc07f9ffe5a
-- statement:
--   The P2 M Global Theory Flat Model Generic Push eps alg  2fc07f9ffe5a construction uses the P2 M Global Theory Flat Model Generic Push eps alg  2fc07f9ffe5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingSectionCompatibility.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingSectionCompatibility.lean#L25-L29

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_d6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecValAt
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_2d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingSectionCompatibility
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
noncomputable section
open GlobalTheory GlobalTheory.FlatModel GlobalTheory.FlatModel.GenericPush

theorem P2M_GlobalTheory_FlatModel_GenericPush_eps_alg__2fc07f9ffe5a {S : Type} [CommRing S] (a : S) :
    spMap (epsMul a) ≫ spMap (algebraMap S (DualNumber S)) = spMap (algebraMap S (DualNumber S)) := by sorry

alias «GlobalTheory».«FlatModel».«GenericPush».«eps_alg'» := P2M_GlobalTheory_FlatModel_GenericPush_eps_alg__2fc07f9ffe5a
