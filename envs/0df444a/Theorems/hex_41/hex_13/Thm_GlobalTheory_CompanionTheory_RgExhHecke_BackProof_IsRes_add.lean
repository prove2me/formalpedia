-- Prove2me | Theorems.hex_41.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_add
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.BackProof.IsRes.add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:23:01.396673+00:00
-- url     : https://prove2.me/theorems/4113362d-4eac-57e8-89ba-44308c78d98a
-- title:
--   Is Res: add
-- statement:
--   The Is Res construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeBackward.lean#L28-L30

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_CompanionTheory_RgExhHecke_CayleyOm_PolF_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}

theorem GlobalTheory.CompanionTheory.RgExhHecke.BackProof.IsRes.add {T U : Module.End ℂ M} {T' U' : Module.End ℂ S} (h : IsRes S T T') (k : IsRes S U U') :
    IsRes S (T + U) (T' + U') := by sorry
