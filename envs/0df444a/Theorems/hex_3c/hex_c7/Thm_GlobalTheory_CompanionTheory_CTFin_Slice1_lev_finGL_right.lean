-- Prove2me | Theorems.hex_3c.hex_c7.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_finGL_right
-- name    : GlobalTheory.CompanionTheory.CTFin.Slice1.lev_finGL_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:17:36.384992+00:00
-- url     : https://prove2.me/theorems/3cc78a02-6090-523f-861a-f1396c095f64
-- title:
--   Slice1: lev fin GL right
-- statement:
--   The Slice1 construction uses the lev fin GL right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommuteRtOfMemZalg.lean#L123-L136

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

theorem GlobalTheory.CompanionTheory.CTFin.Slice1.lev_finGL_right (m : GA E r) (k : GL (Fin r) (Af E)) (m₂ : GA E s) (t : GL (Fin (r + s)) (Af E))
    (c : GL (Fin (r + s)) (Cinf E)) :
    lev (Ad E) r s (m * finGL E r k, m₂) * finGL E (r + s) t * infGL E (r + s) c =
      lev (Ad E) r s (m, m₂) * finGL E (r + s) t * infGL E (r + s) c *
        finGL E (r + s) (t⁻¹ * lev (Af E) r s (k, 1) * t) := by sorry
