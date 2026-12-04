-- Prove2me | solution 1 for Formalism.L2.Col.rll_sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:29.590141+00:00
-- url     : https://prove2.me/submissions/30348c95-40cd-4c19-845a-09e9e9e2cccd

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_c4.hex_e9.Thm_Formalism_UG_P_afsplitI_ne
import Theorems.hex_37.hex_3b.Thm_Formalism_UG_P_afsplitI_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 F))) (w : HeightOneSpectrum (𝓞 F)) :
    (∑ v ∈ S, (afsplitI v 1 : Formalism.L2.Herm.Af F)) w = open Classical in if w ∈ S then 1 else 0 := by
  classical
  have h : (∑ v ∈ S, (afsplitI v 1 : Formalism.L2.Herm.Af F)) w = ∑ v ∈ S, (afsplitI v 1 : Formalism.L2.Herm.Af F) w :=
    map_sum (evalV F w) _ _
  rw [h]
  by_cases hw : w ∈ S
  · rw [if_pos hw, Finset.sum_eq_single w]
    · exact afsplitI_self w 1
    · intro v _ hv; exact afsplitI_ne v w (Ne.symm hv) 1
    · intro h'; exact absurd hw h'
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun v hv => afsplitI_ne v w ?_ 1
    rintro rfl; exact hw hv
end Formalism.L2.Col
