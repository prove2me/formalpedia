-- Prove2me | Theorems.hex_2e.hex_3e.Thm_GlobalTheory_HeightCounting_isSSRep_rbarOf
-- name    : GlobalTheory.HeightCounting.isSSRep_rbarOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:50.302702+00:00
-- url     : https://prove2.me/theorems/2e3eff17-4217-5d91-918f-77db4bc09f6e
-- title:
--   Height Counting: is SSRep rbar Of
-- statement:
--   The Height Counting construction uses the is SSRep rbar Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenKerMapRep.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsOpenKerMapRep.lean#L80-L85

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_50.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocAutHodgeTateWeightsLevelZeroDef
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RbarData
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemisimplificationMatrixRepSameCharpolyStatement
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyCoeffCongrSamePlaceStatement
import Definitions.hex_88.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerMapRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting

theorem GlobalTheory.HeightCounting.isSSRep_rbarOf {D : D7} {X : LocNd (lay0 D)} (Y : LocAut X) (σ : D.what₂.FT) (lam : D.what₂.places.Pl) :
    IsSSRep (rbarOf Y σ lam) := by sorry
