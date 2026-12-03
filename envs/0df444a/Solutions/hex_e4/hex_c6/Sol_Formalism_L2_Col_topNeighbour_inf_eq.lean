-- Prove2me | solution 1 for Formalism.L2.Col.topNeighbour_inf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:33.030861+00:00
-- url     : https://prove2.me/submissions/770c7de3-c75c-425f-ba8a-e66663bffa11

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_fe.hex_91.Def_Formalism_LocalToGlobal_Columns_NeighbourConjOfTopNeighbour
import Theorems.hex_65.hex_5f.Thm_Formalism_L2_Col_exists_redLat
import Theorems.hex_e0.hex_77.Thm_Formalism_L2_Col_finite_quot_smul
import Theorems.hex_4c.hex_6c.Thm_Formalism_L2_Col_wmp_card_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (Q : HeightOneSpectrum (𝓞 E)) {N Z : Submodule (𝓞 E) (Sp E n)} (hN : Submodule.IsLattice E N)
    (h : IsHeckeNbr Q.asIdeal n N Z) : Z ⊓ N = (conjPrime₂ Q).asIdeal • N := by
  obtain ⟨_, h2, ⟨e⟩⟩ := h
  rw [conjIdeal_asIdeal] at h2 e
  obtain ⟨ρ, hρs, hρk⟩ := exists_redLat hN (conjPrime₂ Q)
  have hle : (conjPrime₂ Q).asIdeal • N ≤ Z ⊓ N := le_inf h2 Submodule.smul_le_right
  haveI : Finite (N ⧸ ((conjPrime₂ Q).asIdeal • N).comap N.subtype) :=
    finite_quot_smul N hN.fg _ (conjPrime₂ Q).ne_bot
  have hpos : 0 < Nat.card (N ⧸ ((conjPrime₂ Q).asIdeal • N).comap N.subtype) := Nat.card_pos
  have c1 : Nat.card (N ⧸ ((conjPrime₂ Q).asIdeal • N).comap N.subtype) =
      Nat.card (Fin n → 𝓞 E ⧸ (conjPrime₂ Q).asIdeal) := by
    rw [← hρk]
    exact Nat.card_congr (ρ.quotKerEquivOfSurjective hρs).toEquiv
  have c2 : Nat.card (N ⧸ (Z ⊓ N).comap N.subtype) = Nat.card (Fin n → 𝓞 E ⧸ (conjPrime₂ Q).asIdeal) :=
    Nat.card_congr e.toEquiv
  rw [← c2] at c1
  rw [wmp_card_quot, wmp_card_quot] at c1
  rw [wmp_card_quot] at hpos
  have hm := AddSubgroup.relIndex_mul_relIndex ((conjPrime₂ Q).asIdeal • N).toAddSubgroup
    (Z ⊓ N).toAddSubgroup N.toAddSubgroup ((Submodule.toAddSubgroup_le _ _).mpr hle)
    ((Submodule.toAddSubgroup_le _ _).mpr inf_le_right)
  rw [c1] at hm hpos
  have h1 : ((conjPrime₂ Q).asIdeal • N).toAddSubgroup.relIndex (Z ⊓ N).toAddSubgroup = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul]; exact hm)
  exact le_antisymm ((Submodule.toAddSubgroup_le _ _).mp (AddSubgroup.relIndex_eq_one.mp h1)) hle
end Formalism.L2.Col
