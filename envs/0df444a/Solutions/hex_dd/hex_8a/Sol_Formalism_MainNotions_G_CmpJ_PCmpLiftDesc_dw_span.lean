-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCmpLiftDesc.dw_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:47:28.531833+00:00
-- url     : https://prove2.me/submissions/23bf55a0-449f-44ee-91b6-499e9697f447

import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLift
import Definitions.hex_f0.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLiftDesc
import Theorems.hex_c5.hex_92.Thm_Formalism_MainNotions_G_CmpJ_PCmpLiftDesc_dw_desc
import Theorems.hex_ff.hex_65.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_dualWeyl_desc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Module Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PCard Formalism.MainNotions.G.CmpJ.PRankGe Formalism.MainNotions.G.CmpJ.PInvLe Formalism.MainNotions.G.CmpJ.PFormsCl Formalism.MainNotions.G.CmpJ.PCmpLift
variable {LL K : Type} [Field LL] [Field K] (e : LL →+* K)
namespace Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
theorem _root_.solution {r n : ℕ} (ν : Fin n → ℕ) :
    Formalism.GradedWeylDivisibility.dualWeyl K r n ν ≤
      Submodule.span K (MvPolynomial.map e '' (Formalism.GradedWeylDivisibility.dualWeyl LL r n ν : Set (MvPolynomial (Fin r × Fin n) LL))) := by
  refine (dualWeyl_desc e ν).trans (Submodule.span_mono ?_)
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨Q, dw_desc e ν hQ, rfl⟩
end Formalism.MainNotions.G.CmpJ.PCmpLiftDesc
