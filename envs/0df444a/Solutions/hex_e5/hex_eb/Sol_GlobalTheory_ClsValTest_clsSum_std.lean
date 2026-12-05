-- Prove2me | solution 1 for GlobalTheory.ClsValTest.clsSum_std
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:01.332544+00:00
-- url     : https://prove2.me/submissions/260f48e9-b067-47fb-ab35-faec2dd870d2

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_StandardLatticeGoodPlace
import Definitions.hex_d8.hex_3e.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PowSqEqOneOfKilledBy
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_NotLatsOKEven
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_ClsValTest_latsOK_std
import Theorems.hex_ee.hex_6c.Thm_GlobalTheory_ClsValTest_zCard_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.ClsValTest
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
theorem solution (σ : c.F →+* ℂ) (X : Data E (Dw.p + Dw.q)) (hr : X.p0 + q0 = Dw.p + Dw.q)
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
    (idx : Fin g ≃ X.Ψ × Fin (Dw.p + Dw.q)) (eL : LtN Dw n ≃ Harm.Var X.Ψ q0 X.p0 (Fin n)) (l₂ : Geo.Tor.Level H)
    (w : (Fin n → LevQ Dw l₂) → c.F) (P : MvPolynomial (LtN Dw n) c.F) (L : Lt E (Dw.p + Dw.q)) (v : TF n g)
    (Y : (Fin n → LevQ Dw l₂) → Matrix (Fin n) (Fin (Dw.p + Dw.q)) E) (x : Frame X.Ψ (Dw.p + Dw.q)) :
    clsSum σ X hr bas idx eL (fun _ : Unit => w) (fun _ => ⟨stdLat E n⟩) (fun _ => l₂.M) (fun _ => 1) 1 (fun _ => 1)
      (fun _ => P) L v (fun _ => Y) x =
    ((Nat.card (Fin n → LevQ Dw l₂) : ℂ))⁻¹ *
      thP X hr bas idx (gphi X bas (H.w0 : E) (stdLat E n) L v (fun q => σ (w q)) Y)
        (MvPolynomial.rename eL (MvPolynomial.map σ P)) x := by
  have hz := zCard_ne_zero Dw (latsOK_std l₂ n Unit) ()
  have hm : (⟨stdLat E n⟩ : GenLat E n).mIdx l₂.M (Dw.p + Dw.q) =
      (⟨stdLat E n⟩ : GenLat E n).zCard l₂.M (Dw.p + Dw.q) := by
    have e : (⟨stdLat E n⟩ : GenLat E n).Ln = stdLat E n := inf_idem _
    rw [GenLat.mIdx, GenLat.zCard, e]
  have hz' : (((⟨stdLat E n⟩ : GenLat E n).zCard l₂.M (Dw.p + Dw.q) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hz
  simp only [clsSum, Finset.univ_unique, Finset.sum_singleton, hm, map_mul, map_inv₀, map_natCast, map_one]
  congr 1
  push_cast
  field_simp
