-- Prove2me | solution 1 for Formalism.L2.G.Triv.inf_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:28:25.304543+00:00
-- url     : https://prove2.me/submissions/6692b5e9-83ab-49e7-b8fb-17f4981a3419

import Definitions.hex_6e.hex_e9.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_GramTotallyDefinite
import Definitions.hex_10.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_ProGTransfer
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_ec.hex_b4.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_SmallOrderPrimeLogSumBound
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ce.hex_71.Thm_Formalism_L2_G_Cmp_mem_map_conj
import Theorems.hex_22.hex_84.Thm_Formalism_L2_G_Triv_trivStabU
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Triv
open Formalism.BasicNotions Formalism.MainNotions Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.G.Triv
theorem _root_.solution (D : D7) (Lv : LevelData D) (u : D.what₂.Word) (c : (D.mem u).C.cls 0) :
    ratPts D.sp.cm.sig D.sp.gram0 (FiniteAdeleRing (𝓞 D.host.F) D.host.F) ⊓
      (Lv u).U.map (MulAut.conj ((Lv u).y c : GL (Fin D.R.k) _)).toMonoidHom = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨⟨γ, hγ, rfl⟩, hz⟩
  have h1 := (Cmp.mem_map_conj (Lv u).U _ _).1 hz
  have h2 : (⟨γ, hγ⟩ : UJ (D.sp.cm.sig : D.host.E →+* D.host.E) D.sp.gram0) = 1 :=
    trivStabU (Lv u) D.host.g_prime D.host.g_ne ((Lv u).y c) ⟨γ, hγ⟩ (Subgroup.mem_subgroupOf.2 h1)
  have h3 : γ = 1 := congrArg Subtype.val h2
  rw [Subgroup.mem_bot, h3, map_one]
end Formalism.L2.G.Triv
