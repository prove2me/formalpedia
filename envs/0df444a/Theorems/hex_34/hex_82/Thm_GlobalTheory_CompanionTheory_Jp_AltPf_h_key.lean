-- Prove2me | Theorems.hex_34.hex_82.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_h_key
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.h_key
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:41.645043+00:00
-- url     : https://prove2.me/theorems/34829aaf-51e7-53c8-9445-f3499328176d
-- title:
--   Alt Pf: h key
-- statement:
--   The Alt Pf construction uses the h key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L81-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L81-L113

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
  [IsFractionRing O L]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.h_key (hIw : JpIw) (hHgt : JpHgt) [Fintype (IsLocalRing.ResidueField O)] {ϖ : O} (hϖ : Irreducible ϖ)
    {w : Lˣ} (hw : (w : L) = algebraMap O L ϖ) {nv : Lˣ →* ℝ≥0} (hnv : NvOK (O := O) nv w)
    {h : GL (Ix n) L → ℝ≥0} (hh : IsHgt (O := O) nv h) (κ κ' : GL (Ix n) O)
    (a d : GL (Fin n) L) (b : Matrix (Fin n) (Fin n) L)
    (e : inL κ * tauM w = pM a d b * inL κ') (y : Matrix (Fin n) (Fin n) O) :
    h (inL κ * nU ((w⁻¹ : Lˣ).1 • y.map (algebraMap O L))) *
        (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD (resK κ')) =
      (Fintype.card (IsLocalRing.ResidueField O) : ℝ≥0) ^ (2 * iD (resK (κ' * nU y))) := by sorry
