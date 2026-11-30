-- Prove2me | Theorems.hex_3a.hex_53.Thm_GlobalTheory_CompanionTheory_LeviChain_ad_two
-- name    : GlobalTheory.CompanionTheory.LeviChain.ad_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:45.765378+00:00
-- url     : https://prove2.me/theorems/3a537f72-df07-5e30-82f6-85fd2ca09d1e
-- title:
--   Levi Chain: ad two
-- statement:
--   The Levi Chain construction uses the ad two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L206-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L206-L237

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}

theorem GlobalTheory.CompanionTheory.LeviChain.ad_two (hm : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) (hx : x ∈ SU V lev) :
    ∑ i : Pos n, ∑ k : Pos n, (if i.1.2 = p ∧ k.1 = (i.1.1, q) then (1 : ℂ) else 0) • cre k (ann i x) =
      ∑ r, dT lev r q (cT lev r p x) := by sorry
