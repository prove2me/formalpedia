-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.je_natAct_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:47:06.055504+00:00
-- url     : https://prove2.me/submissions/96f28825-3c2d-4396-8abd-572d6bbb3c31

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_27.hex_85.Thm_Formalism_MainNotions_G_LatticeSystems_je_prod_smul
import Theorems.hex_5b.hex_9e.Thm_Formalism_MainNotions_G_LatticeSystems_je_subst_vEmb
import Theorems.hex_a2.hex_92.Thm_Formalism_MainNotions_G_LatticeSystems_je_gPos_inv
import Theorems.hex_bc.hex_fb.Thm_Formalism_MainNotions_G_LatticeSystems_je_loc_apply
import Theorems.hex_96.hex_3c.Thm_Formalism_MainNotions_G_LatticeSystems_je_natAct_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (A : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (F : ∀ v, Pol G v) :
    G.P.natAct A (∏ v, G.P.vEmb v (F v)) = ∏ v, G.P.vEmb v (je_loc G v (A v) (F v)) := by
  have step1 : G.P.subst (fun v s => G.P.gPos v s ((A v)⁻¹ : GL (Fin (G.P.m + 1)) (G.P.Qq v)))
      (∏ v, G.P.vEmb v (F v)) =
      ∏ v, G.P.vEmb v (blockAct G.Kf (fun s => (je_g G v (A v) s)⁻¹) (F v)) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    rw [je_subst_vEmb]
    have e : (fun s => G.P.gPos v s ((A v)⁻¹ : GL (Fin (G.P.m + 1)) (G.P.Qq v))) =
        fun s => (je_g G v (A v) s)⁻¹ := funext fun s => je_gPos_inv G v (A v) s
    rw [e]
  rw [je_natAct_apply, step1, je_prod_smul]
  apply Finset.prod_congr rfl
  intro v _
  rw [je_loc_apply, map_smul]
end Formalism.MainNotions.G.LatticeSystems
