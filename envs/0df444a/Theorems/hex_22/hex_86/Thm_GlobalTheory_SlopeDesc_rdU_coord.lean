-- Prove2me | Theorems.hex_22.hex_86.Thm_GlobalTheory_SlopeDesc_rdU_coord
-- name    : GlobalTheory.SlopeDesc.rdU_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:38:40.475817+00:00
-- url     : https://prove2.me/theorems/2286edf1-0fc6-5efe-8fa7-229baabe98fe
-- title:
--   Slope Desc: rd U coord
-- statement:
--   The Slope Desc construction uses the rd U coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanGeTransferDictionary.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanGeTransferDictionary.lean#L54-L68

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_57.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValuesStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.FieldBC GlobalTheory.FieldBCModel GlobalTheory.FlatLine GlobalTheory.OneMapAll Filter
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.SlopeDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {U' : ∀ σ : c'.F →+* ℂ, Unf Xo c' σ r} {xr : ℝ}

theorem GlobalTheory.SlopeDesc.rdU_coord {σ : c.F →+* ℂ} (V : Unf Xo c σ r) {d n N : ℕ} {b bs : Fin d → c'.F} {s : Fin n → (c'.F →+* ℂ)}
    (hs : ∀ k a, s k (incF c c' hle a) = σ a)
    (hd : ∀ i j, ∑ k, s k (bs j) * s k (b i) = if i = j then (N : ℂ) else 0) {fs : Fin d → Rul Xo c}
    (hf : ∀ j, GlobalTheory.CoefChangeCompare.Natural c (fs j)) (j : Fin d) :
    rdU V ((N : c.F) • fs j) =
      ∑ k, s k (bs j) • rdExt hle (s k) (hs k) V (∑ i, b i • rulBC hle (fs i)) := by sorry
