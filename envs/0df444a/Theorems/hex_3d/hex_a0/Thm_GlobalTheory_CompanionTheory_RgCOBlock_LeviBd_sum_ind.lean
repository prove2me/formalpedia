-- Prove2me | Theorems.hex_3d.hex_a0.Thm_GlobalTheory_CompanionTheory_RgCOBlock_LeviBd_sum_ind
-- name    : GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.sum_ind
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:48:41.528605+00:00
-- url     : https://prove2.me/theorems/3da0dd2a-e415-5687-bf64-712c0e5c0d9a
-- title:
--   Levi Bd: sum ind
-- statement:
--   The Levi Bd construction uses the sum ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L328-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithTotalBoundary.lean#L328-L336

import Mathlib
import Definitions.hex_53.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_Bdy
import Definitions.hex_4f.hex_46.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_OrderedCreationCommutesPastLevi
import Definitions.hex_40.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithTotalBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open Formalism.REAL (GlRel KHighest IsWeight qdet Tm qminor)
open CompanionTheory.D.LK (Pos Cn ann cre lift bd cpt allT wt ev)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory.CompanionTheory.RgCOBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgCOBlock GlobalTheory.CompanionTheory.RgCOBlock.LeviBd
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {p q : Fin n}

theorem GlobalTheory.CompanionTheory.RgCOBlock.LeviBd.sum_ind {M : Type*} [AddCommGroup M] [Module ℂ M] {u v : Fin n} (h : u < v) (f : Pos n → M) :
    ∑ k : Pos n, (if k.1.1 = u ∧ k.1.2 = v then (1 : ℂ) else 0) • f k = f ⟨(u, v), h⟩ := by sorry
