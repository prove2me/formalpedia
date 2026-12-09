-- Prove2me | solution 1 for Formalism.L2.Col.GSD.Ev.mem_Fi_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:00:36.58348+00:00
-- url     : https://prove2.me/submissions/b4427a9e-0580-4b00-a85b-b41f5e285c88

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Theorems.hex_cb.hex_28.Thm_Formalism_L2_Col_GSD_Ev_invAt_of_mem_Fi
import Theorems.hex_7f.hex_7b.Thm_Formalism_L2_Col_GSD_Ev_mem_Fi_of_invAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)
namespace Formalism.L2.Col.GSD.Ev
theorem _root_.solution (h : S.Ok) (F : S.Cl → E.Y → ℂ) : F ∈ E.Fi ↔ E.InvAt F :=
  ⟨E.invAt_of_mem_Fi, E.mem_Fi_of_invAt h⟩
end Formalism.L2.Col.GSD.Ev
