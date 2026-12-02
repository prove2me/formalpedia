-- Prove2me | solution 1 for UnitaryProducts.PaperProof.oscillation_inverse_time_budget
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:37:28.878381+00:00
-- url     : https://prove2.me/submissions/098f8e39-9a50-4acb-886a-4912021259a8

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_7f.hex_f7.Def_UnitaryProducts_PaperProof_ExTruncationBits
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_cb.hex_53.Def_UnitaryProducts_PaperProof_OscillationFineSteps
public import Theorems.hex_7f.hex_ad.Thm_UnitaryProducts_PaperProof_oscillation_inverse_time_tolerance

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {T ε b c : ℝ} (hT : 0 < T)
    (hε : ε ≤ c / T ^ 2) (hb : b ≤ c / T ^ 2) :
    T * (ε + b) ≤ 2 * c / T := by
  rw [mul_add, show 2 * c / T = c / T + c / T by ring]
  exact add_le_add ((oscillation_inverse_time_tolerance hT).2 hε)
    ((oscillation_inverse_time_tolerance hT).2 hb)
end UnitaryProducts.PaperProof
