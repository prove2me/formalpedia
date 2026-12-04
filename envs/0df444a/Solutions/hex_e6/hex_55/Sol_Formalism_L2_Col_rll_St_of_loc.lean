-- Prove2me | solution 1 for Formalism.L2.Col.rll_St_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:57.732389+00:00
-- url     : https://prove2.me/submissions/6de294c9-95ab-4aa8-9cf2-36dbc05cb3f0

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_cd.hex_3e.Thm_Formalism_L2_Col_rll_int_of_loc
import Theorems.hex_62.hex_83.Thm_Formalism_L2_Col_rll_mem_St_iff
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_fc.hex_e2.Thm_Formalism_UG_P_afsplit_prV_int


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h : ∀ v : HeightOneSpectrum (𝓞 F), ∃ u ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)),
      bc (prV (E := E) v) u = bc (prV (E := E) v) x) :
    x ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
  rw [rll_mem_St_iff]
  constructor
  · intro i j
    refine rll_int_of_loc _ fun v => ?_
    obtain ⟨u, hu, hux⟩ := h v
    have e : prV (E := E) v ((x : Matrix (Fin n) (Fin n) _) i j) = prV (E := E) v ((u : Matrix (Fin n) (Fin n) _) i j) :=
      congrArg (fun g : GL (Fin n) (E ⊗[F] v.adicCompletion F) =>
        (g : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j) hux.symm
    rw [e]
    exact afsplit_prV_int v _ (((rll_mem_St_iff n u).1 hu).1 i j)
  · intro i j
    refine rll_int_of_loc _ fun v => ?_
    obtain ⟨u, hu, hux⟩ := h v
    have hux' : bc (prV (E := E) v) u⁻¹ = bc (prV (E := E) v) x⁻¹ := by rw [map_inv, map_inv, hux]
    have e : prV (E := E) v (((x⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) _) i j) =
        prV (E := E) v (((u⁻¹ : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Matrix (Fin n) (Fin n) _) i j) :=
      congrArg (fun g : GL (Fin n) (E ⊗[F] v.adicCompletion F) =>
        (g : Matrix (Fin n) (Fin n) (E ⊗[F] v.adicCompletion F)) i j) hux'.symm
    rw [e]
    exact afsplit_prV_int v _ (((rll_mem_St_iff n u).1 hu).2 i j)
end Formalism.L2.Col
