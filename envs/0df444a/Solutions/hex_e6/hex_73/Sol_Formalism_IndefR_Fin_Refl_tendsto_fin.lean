-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.tendsto_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:42.001432+00:00
-- url     : https://prove2.me/submissions/f7212bfa-50fe-42da-a0c9-6b0d0f08a612

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl
import Theorems.hex_f8.hex_92.Thm_Formalism_IndefR_Fin_U1_finNhd
import Theorems.hex_26.hex_89.Thm_Formalism_IndefR_Fin_U1_int_of_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution {α : Type*} {l : Filter α} (z : α → Af F)
    (h : ∀ N : ℕ, N ≠ 0 → ∀ᶠ t in l, ∀ v, ‖z t v‖ ≤ ‖(N : v.adicCompletion F)‖) : Tendsto z l (𝓝 0) := by
  intro U hU
  obtain ⟨N, hN, hNU⟩ := finNhd U hU
  rw [Filter.mem_map]
  filter_upwards [h N (by omega)] with t ht
  obtain ⟨y, hy, e⟩ := int_of_le (z t) N 1 (by omega) fun v => by rw [Nat.cast_one, norm_one, mul_one]; exact ht v
  show z t ∈ U
  rw [e]; exact hNU y hy
end Formalism.IndefR.Fin.Refl
