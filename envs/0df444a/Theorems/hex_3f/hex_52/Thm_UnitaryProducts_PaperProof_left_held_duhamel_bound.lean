-- Prove2me | Theorems.hex_3f.hex_52.Thm_UnitaryProducts_PaperProof_left_held_duhamel_bound
-- name    : UnitaryProducts.PaperProof.left_held_duhamel_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:31:47.748924+00:00
-- url     : https://prove2.me/theorems/3f52e175-e229-59dd-8fc5-bd0b3480af92
-- title:
--   Paper Proof: left held duhamel bound
-- statement:
--   The raw held product's Duhamel comparison is bounded by a runtime-independent
--   constant. The held evolution is identified with the sample product by the
--   existing piecewise-product identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean#L81-L91
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LeftHeld.lean#L81-L91

module
public import Definitions.hex_33.hex_37.Def_UnitaryProducts_PaperProof_BurgarthScaling
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_36.hex_ba.Def_UnitaryProducts_PaperProof_LeftHeld
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set Real MeasureTheory
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.left_held_duhamel_bound {H Hd U V : ℝ → 𝕄} {T : ℕ} (hT : 0 < T)
    {D : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ D)
    (hKr : IsRegulated (fun t ↦ H (t / T)) 0 T)
    (hGr : IsRegulated (fun t ↦ H ((⌊t⌋ : ℝ) / T)) 0 T)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hV : IsEvolution (fun t ↦ H ((⌊t⌋ : ℝ) / T)) V 0 T) :
    ‖V T - U T‖ ≤ ∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖ ∧
    (∫ t in (0 : ℝ)..T, ‖H (t / T) - H ((⌊t⌋ : ℝ) / T)‖) ≤ D := by sorry
