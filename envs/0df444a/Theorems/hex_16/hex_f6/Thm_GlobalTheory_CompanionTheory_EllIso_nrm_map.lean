-- Prove2me | Theorems.hex_16.hex_f6.Thm_GlobalTheory_CompanionTheory_EllIso_nrm_map
-- name    : GlobalTheory.CompanionTheory.EllIso.nrm_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:55:34.770565+00:00
-- url     : https://prove2.me/theorems/16f666c2-8b52-51bb-87ee-f01abe3ccb4e
-- title:
--   Ell Iso: nrm map
-- statement:
--   The Ell Iso construction uses the nrm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticTermOfIsotropic.lean#L125-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticTermOfIsotropic.lean#L125-L132

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_c4.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticTermOfIsotropic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open Polynomial NumberField
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllIso
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.EllIso.nrm_map (τ : E →+* ℂ) (d : GL (Fin n) E) :
    (nrm d).val.map τ = d.val.map τ * ((d⁻¹ : GL (Fin n) E).val.map τ)ᴴ := by sorry
