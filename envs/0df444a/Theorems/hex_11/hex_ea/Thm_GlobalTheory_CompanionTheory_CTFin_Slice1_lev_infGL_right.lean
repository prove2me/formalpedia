-- Prove2me | Theorems.hex_11.hex_ea.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL_right
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice1.lev_infGL_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:16:51.438606+00:00
-- url     : https://prove2.me/theorems/11ea48fa-2cbf-5cf8-8341-38df2846744b
-- title:
--   Slice1: lev inf GL right
-- statement:
--   The Slice1 construction uses the lev inf GL right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L113-L121

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_1f.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimCoefficientsFiniteDetermining
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.Slice1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.CTFin.Slice1.lev_infGL_right (g : GA E r) (y : GL (Fin r) (Cinf E)) (m₂ : GA E s) (t : GL (Fin (r + s)) (Af E))
    (c : GL (Fin (r + s)) (Cinf E)) :
    lev (Ad E) r s (g * infGL E r y, m₂) * finGL E (r + s) t * infGL E (r + s) c =
      lev (Ad E) r s (g, m₂) * finGL E (r + s) t * infGL E (r + s) (lev (Cinf E) r s (y, 1) * c) := by sorry
