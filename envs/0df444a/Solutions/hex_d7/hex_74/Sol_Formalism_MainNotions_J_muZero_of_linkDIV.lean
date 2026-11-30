-- Prove2me | solution 1 for Formalism.MainNotions.J.muZero_of_linkDIV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:37.745899+00:00
-- url     : https://prove2.me/submissions/889a0868-a2d7-48fc-9a4c-f881d1054dc0

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) {Cabs CH : ℝ} (h : LinkDIV Fm Cabs CH) : MuZero Fm := by
  unfold LinkDIV at h
  obtain ⟨C, x0, hx0⟩ := h
  refine ⟨x0, fun x hx i => ?_⟩
  have h1 := hx0 x hx i
  unfold LinkDIV_at at h1
  exact h1.2.2.1
end Formalism.MainNotions.J
