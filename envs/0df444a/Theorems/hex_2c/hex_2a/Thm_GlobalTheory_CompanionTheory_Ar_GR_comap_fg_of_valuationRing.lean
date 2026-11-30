-- Prove2me | Theorems.hex_2c.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_GR_comap_fg_of_valuationRing
-- name    : GlobalTheory.CompanionTheory.Ar.GR.comap_fg_of_valuationRing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:21.694329+00:00
-- url     : https://prove2.me/theorems/2c2a7442-6812-4039-8dcd-98445ad6b743
-- title:
--   GR: comap fg of valuation Ring
-- statement:
--   The GR construction uses the comap fg of valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ComapFgOfValuationRing.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ComapFgOfValuationRing.lean#L8-L43

import Mathlib
import Definitions.hex_14.hex_25.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ComapFgOfValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR

theorem GlobalTheory.CompanionTheory.Ar.GR.comap_fg_of_valuationRing (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    (ι κ : Type) [Fintype ι] [Fintype κ] (φ : (ι → R) →ₗ[R] (κ → R)) (W : Submodule R (κ → R))
    (hW : W.FG) : (W.comap φ).FG := by sorry
