-- Prove2me | Theorems.hex_02.hex_11.Thm_PositivityTheory_RgJS_CauchySplitting_fin
-- name    : PositivityTheory.RgJS.CauchySplitting.fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:34:15.725293+00:00
-- url     : https://prove2.me/theorems/021139e0-a69d-5f2e-b996-e943250cf7d5
-- title:
--   Cauchy Splitting: fin
-- statement:
--   The Cauchy Splitting construction uses the fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L59-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/CauchyLocalisation/PolyMulGaussianLeConst.lean#L59-L99

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_da.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLocalisation_PolyMulGaussianLeConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Classical
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.CauchySplitting
variable {ι L : Type} [Zero L]
variable (F : ι → L → ℂ) (h0 : ∀ w, F w 0 = 1) (hs : ∀ w, Summable fun l => ‖F w l‖)
include h0 hs

theorem PositivityTheory.RgJS.CauchySplitting.fin (T : Finset ι) :
    Summable (fun l : {l : ι →₀ L // l.support ⊆ T} => ‖Φ F l.1‖) ∧
    HasSum (fun l : {l : ι →₀ L // l.support ⊆ T} => Φ F l.1) (∏ w ∈ T, ∑' l, F w l) ∧
    HasSum (fun l : {l : ι →₀ L // l.support ⊆ T} => ‖Φ F l.1‖) (∏ w ∈ T, ∑' l, ‖F w l‖) := by sorry
