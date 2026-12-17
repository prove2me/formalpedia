-- Prove2me | Theorems.hex_2a.hex_b7.Thm_GlobalTheory_HodgeLogBd_abs_lnRatio_le
-- name    : GlobalTheory.HodgeLogBd.abs_lnRatio_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:59:55.666941+00:00
-- url     : https://prove2.me/theorems/2ab7b965-43c9-579e-8235-ee505fabf819
-- title:
--   Hodge Log Bd: abs ln Ratio le
-- statement:
--   The Hodge Log Bd construction uses the abs ln Ratio le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialLogGrowthBound.lean#L88-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialLogGrowthBound.lean#L88-L115

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_63.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialLogGrowthBound
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.GradedNorm GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.HodgeLogBd
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s) (Φ : s.Flag)

theorem GlobalTheory.HodgeLogBd.abs_lnRatio_le {C : ℝ} (hC : x.IsMuExp C) (k : s.Comp) (σ : D.what₂.LL →+* ℂ) (n : Pad.Letter S.Dw → ℤ)
    (p : Pts (Φ.C k).Y σ) (hp : (Φ.C k).π (under p) ∉ genBd s.T.Z) :
    |lnRatio (metsOf x Φ k none σ n) (refMet x Φ k σ n) p| ≤
      (∑ z : Pad.Letter S.Dw, |(n z : ℝ)|) / 2 * (C * Real.log (rFlag x Φ k σ p)) := by sorry
