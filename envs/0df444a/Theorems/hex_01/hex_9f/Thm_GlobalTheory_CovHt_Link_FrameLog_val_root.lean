-- Prove2me | Theorems.hex_01.hex_9f.Thm_GlobalTheory_CovHt_Link_FrameLog_val_root
-- name    : GlobalTheory.CovHt.Link.FrameLog.val_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T06:47:39.921277+00:00
-- url     : https://prove2.me/theorems/019f1cbe-3fa2-5888-a8cc-4f38eb600c1b
-- title:
--   Frame Log: val root
-- statement:
--   The Frame Log construction uses the val root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L167-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteNormLeExpWeightGap.lean#L167-L187

import Mathlib
import Definitions.hex_37.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSymEqSingle
import Definitions.hex_cf.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormLeExpWeightGap
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.FrameLog
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {v : HeightOneSpectrum (𝓞 F)} (ε : Ext v) (y : AlgPt Y)

theorem GlobalTheory.CovHt.Link.FrameLog.val_root (hx : IsIntegrallyClosed (Y.X.presheaf.stalk (below y.1))) (f : Y.Fn) (T EM EQ V : Y.Fnˣ) {r : ℝ}
    {nM nQ q τ rn : ℕ} (hM : 0 < nM) (hQ : 0 < nQ) (hq : 0 < q) (hr : r * q = rn)
    (hX : RegAt (below y.1) (f ^ nM * (EM : Y.Fn) ^ τ)) (hY : RegAt (below y.1) (EQ : Y.Fn))
    (hV : UnitAt (below y.1) (V : Y.Fn))
    (h : EM ^ (τ * (nQ * q)) * EQ ^ (nM * τ * rn) * V = T ^ (nM * (nQ * q))) :
    ε.w (valAt y.1 (f * T)) = ε.w (valAt y.1 (f ^ nM * (EM : Y.Fn) ^ τ)) ^ (1 / (nM : ℝ)) *
      (ε.w (valAt y.1 (1 ^ nQ * (EQ : Y.Fn) ^ 1)) ^ (1 / (nQ : ℝ))) ^ ((τ : ℝ) * r) *
      Real.exp (Real.log (ε.w (valAt y.1 (V : Y.Fn))) / ((nM * (nQ * q) : ℕ) : ℝ)) := by sorry
