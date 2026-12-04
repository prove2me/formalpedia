-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.lvFil_sep_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:03:21.927379+00:00
-- url     : https://prove2.me/submissions/a9610568-44dd-489a-ae75-7aebc9992603

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_64.hex_58.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvFil
import Theorems.hex_0b.hex_06.Thm_Formalism_MainNotions_N_Ln03_Pf_lvFil_FilV_anti
import Theorems.hex_3d.hex_1d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvFil__V_injective_7bebcfd86648
import Theorems.hex_10.hex_fb.Thm_Formalism_MainNotions_N_Ln03_Pf_lvFil_FilV_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (ℓ : Submodule LL (V ⊗[Qp] B)) [FiniteDimensional LL ℓ] :
    ∃ hi : ℤ, ∀ x ∈ ℓ, ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) hi → x = 0 := by
  let S : ℤ → Submodule LL ℓ := fun a => (FilV PD (LL := LL) (V := V) a).comap ((ιV PD (LL := LL) (V := V)).comp ℓ.subtype)
  have hS : Antitone S := fun a b h => Submodule.comap_mono (lvFil_FilV_anti PD h)
  obtain ⟨k0, hk0⟩ := IsArtinian.monotone_stabilizes
    (⟨fun k : ℕ => OrderDual.toDual (S k), fun i j h => OrderDual.toDual_le_toDual.mpr
      (hS (by exact_mod_cast h))⟩ : ℕ →o (Submodule LL ℓ)ᵒᵈ)
  refine ⟨k0, fun x hx hxk => ?_⟩
  have hall : ∀ a, ιV PD (LL := LL) (V := V) x ∈ FilV PD (LL := LL) (V := V) a := by
    intro a
    have h1 : (⟨x, hx⟩ : ℓ) ∈ S k0 := hxk
    have h3 : OrderDual.toDual (S k0) = OrderDual.toDual (S ((k0 + a.toNat : ℕ) : ℤ)) :=
      hk0 (k0 + a.toNat) (by omega)
    have h4 : S k0 = S ((k0 + a.toNat : ℕ) : ℤ) := OrderDual.toDual.injective h3
    have h5 : S ((k0 + a.toNat : ℕ) : ℤ) ≤ S a := hS (by push_cast; omega)
    exact h5 (h4 ▸ h1)
  exact lvFil_ιV_injective PD (by rw [map_zero]; exact lvFil_FilV_sep PD _ hall)
end Formalism.MainNotions.N.Ln03.Pf
