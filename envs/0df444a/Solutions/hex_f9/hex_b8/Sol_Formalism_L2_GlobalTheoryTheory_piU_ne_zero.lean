-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.piU_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:03.714564+00:00
-- url     : https://prove2.me/submissions/6decb6a0-85c9-4b84-8911-e888a051f92b

import Definitions.hex_e4.hex_88.Def_Formalism_LocalToGlobal_GlobalTheory_MemCompanion
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {D : D7} {H : HermCols D} (aT : ∀ u, AtT D u (H.vT u) (H.Fv u)) (u : D.what₂.Word) :
    conjInt D (aT u).piU ≠ 0 := by
  intro h
  have h1 := (aT u).piU_norm
  have h2 : D.host.conj ((aT u).piU : D.host.E) = 0 := congrArg Subtype.val h
  rw [h2, mul_zero] at h1
  exact (Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero) h1.symm
end Formalism.L2.GlobalTheoryTheory
