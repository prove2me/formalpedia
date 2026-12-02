-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.qvOf_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:20.862327+00:00
-- url     : https://prove2.me/submissions/b4c6a211-2c74-4d2e-8a99-72b6ea8d0af7

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_51.hex_28.Thm_Formalism_L2_Fam_DivCQ_mem_QpOf
import Theorems.hex_43.hex_ad.Thm_Formalism_L2_Fam_DivCQ_absNorm_mem_above

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (Tp : TupTied D C nch) (hf : XiRamFin Tp) (hd : QDegOne Tp) (μ : D.what₂.Tup) (v : QPlOf Tp μ) :
    ∃ p ∈ QpOf Tp hf μ, p.Prime ∧ qvOf Tp μ v = p := by
  refine ⟨qvOf Tp μ v, ?_, hd μ v.1 v.2, rfl⟩
  obtain ⟨w, hw, hnu⟩ := v.2
  exact (mem_QpOf Tp hf _ _).2 ⟨hd μ v.1 v.2, w, absNorm_mem_above v.1 w hw, hnu⟩
end Formalism.L2.Fam.DivCQ
