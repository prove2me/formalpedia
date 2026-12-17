-- Prove2me | solution 1 for GlobalTheory.FlatTw.twSec_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:10.770484+00:00
-- url     : https://prove2.me/submissions/ee19b88d-cbab-4ad1-9948-0a629b633394

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_7a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSecInhabited
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Theorems.hex_12.hex_75.Thm_GlobalTheory_FlatTw_TwSec_const_spec
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1e.hex_8c.Thm_GlobalTheory_FlatLine_Definite_exists_flatSec
import Theorems.hex_df.hex_1d.Thm_GlobalTheory_FlatLine_hasPts
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.FlatTw
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
variable {U x}
namespace GlobalTheory.FlatTw
theorem _root_.solution :
    (1 ≤ Dw.p + Dw.q → (∀ p : ℕ, p.Prime → l.GoodAt p) → (∀ σ, GoodEmb c σ → IsUnf (U σ)) →
      ∀ (Z : Comp Xo c) (a : c.F), a ≠ 0 → ∃ s : TwSec U x Z 0, s.sig = a • idem Z ∧ (∀ σ, s.cInf σ = ‖σ a‖) ∧
        (∀ w, s.lo w = vAdd w a) ∧ s.degLo = 0) ∧
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E)
      (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l)
      (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ (Dw.p + Dw.q)) (Z : Comp Xo c),
      1 ≤ Dw.p ∧ (∀ σ, GoodEmb c σ → IsUnf (U σ)) ∧ ∀ a : c.F, a ≠ 0 →
        ∃ s : TwSec U x Z 0, s.sig = a • idem Z ∧ (∀ σ, s.cInf σ = ‖σ a‖) ∧ (∀ w, s.lo w = vAdd w a) ∧
          s.degLo = 0 := by
  refine ⟨fun hpq hg hU Z a ha => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, h4⟩ := TwSec.const_spec (x := x) (hasPts U hpq hg hU Z) a ha
    exact ⟨_, h1, h2, h3, h4⟩
  · obtain ⟨E, _, _, _, H, Dw, l, Xo, c, U, Z, τ, hp, hU, ⟨s⟩⟩ := GlobalTheory.FlatLine.Definite.exists_flatSec x
    refine ⟨E, _, _, _, H, Dw, l, Xo, c, U, Z, hp, hU, fun a ha => ?_⟩
    obtain ⟨h1, h2, h3, -, h4⟩ := TwSec.const_spec (x := x) s.hasPts a ha
    exact ⟨_, h1, h2, h3, h4⟩
end GlobalTheory.FlatTw
