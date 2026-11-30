-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.B_scalAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:44:52.477394+00:00
-- url     : https://prove2.me/submissions/d4001482-8676-4255-bad6-e89e9c270dd8

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Theorems.hex_2b.hex_67.Thm_P2M_PositivityTheory_RgUd_Form_U_Shell_nabs_pow__463757226d79
import Theorems.hex_11.hex_34.Thm_PositivityTheory_RgUd_Form_U_Shell_scalAt_mem_Mir
import Theorems.hex_7b.hex_9d.Thm_PositivityTheory_RgUd_Form_U_Shell_blkAt_scalAt
import Theorems.hex_b5.hex_87.Thm_PositivityTheory_RgUd_Form_U_Shell_det_scalAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : MirEq π (m + 1) h s B)
    (z : kˣ) (v w : V) :
    B (π (scalAt k (m + 1) N (by omega) z) v) (π (scalAt k (m + 1) N (by omega) z) w) =
      ((nabs k z ^ (((m : ℝ) + 1) * s) : ℝ) : ℂ) * B v w := by
  have := hB _ (scalAt_mem_Mir m z) v w
  rw [blkAt_scalAt h z, det_scalAt, nabs_pow', ← Real.rpow_natCast_mul (show 0 ≤ nabs k z from NNReal.coe_nonneg _)] at this
  rw [this]
  push_cast
  ring_nf
end PositivityTheory.RgUd.Form.U.Shell
