-- Prove2me | Theorems.hex_42.hex_e7.Thm_GlobalTheory_FrobFilt_ExtPres_isFiniteQC_of_iso
-- name    : GlobalTheory.FrobFilt.ExtPres.isFiniteQC_of_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:55:02.871176+00:00
-- url     : https://prove2.me/theorems/42e7ad0d-a09f-5880-9ec6-9bc683f9d09c
-- title:
--   Ext Pres: is Finite QC of iso
-- statement:
--   The Ext Pres construction uses the is Finite QC of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationExtensionClosed.lean#L110-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationExtensionClosed.lean#L110-L114

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobFilt GlobalTheory.FrobFilt.ExtPres
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}

theorem GlobalTheory.FrobFilt.ExtPres.isFiniteQC_of_iso (P : Pres B) {M : B.X.Modules} (e : M ≅ P.mod) : IsFiniteQC M := by sorry
