-- Prove2me | solution 1 for UnitaryProducts.PaperProof.frameIntegrand_regulated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:54.129046+00:00
-- url     : https://prove2.me/submissions/de223bbf-3308-4341-91da-1ae04acfbf54

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Theorems.hex_83.hex_0b.Thm_UnitaryProducts_Prose_regulated_mul
public import Theorems.hex_96.hex_ae.Thm_UnitaryProducts_Prose_regulated_of_continuousOn
public import Theorems.hex_3e.hex_a7.Thm_UnitaryProducts_Prose_regulated_sub


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {K G V : ℝ → 𝕄} {a b : ℝ}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hVc : ContinuousOn V (Icc a b)) : IsRegulated (frameIntegrand K G V) a b :=
  Prose.regulated_mul (Prose.regulated_mul (Prose.regulated_of_continuousOn hVc.star)
    (Prose.regulated_sub hKr hGr)) (Prose.regulated_of_continuousOn hVc)
end UnitaryProducts.PaperProof
