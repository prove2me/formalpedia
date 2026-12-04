-- Prove2me | solution 1 for Formalism.L2.Ker.descent_table_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:04:21.350748+00:00
-- url     : https://prove2.me/submissions/b36df011-5516-4570-9971-7cc1587dc677

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_4d.hex_62.Thm_Formalism_L2_Ker_kernel_table_spec_degree
import Theorems.hex_dd.hex_a3.Thm_Formalism_L2_Ker_desc_map
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
namespace Formalism.L2.Ker
theorem _root_.solution : DescentTablesAgree := by
  intro X A a b Sall cA cB dg hA hB hsm hrat N N' hN hN' Ξ
  have h := kernel_table_spec_degree X A a b Sall cA cB dg hA hB hsm hrat N N' hN hN' Ξ
  refine ⟨fun m hm => ⟨_, h m hm⟩, fun m hm => ?_⟩
  unfold Amb.descentTableFirst
  rw [← h m hm, desc_map]
end Formalism.L2.Ker
