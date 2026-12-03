-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.card_heckeSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:09:41.639158+00:00
-- url     : https://prove2.me/submissions/8019bac7-0280-4a8c-8ba3-fac8ef6d03bf

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_65.hex_5f.Thm_Formalism_L2_Col_exists_redLat
import Theorems.hex_22.hex_dc.Thm_Formalism_L2_Col_card_quot_iso
import Theorems.hex_b7.hex_ed.Thm_Formalism_L2_Col_isHeckeNbr_iff
import Theorems.hex_74.hex_63.Thm_Formalism_L2_Col_Deco_Ok_replN
import Theorems.hex_27.hex_ec.Thm_Formalism_L2_Col_IsHeckeNbr_eq_glue
import Theorems.hex_05.hex_7d.Thm_Formalism_L2_Col_card_quot_conjP
import Theorems.hex_13.hex_a8.Thm_Formalism_L2_Col_exists_heckeNbr_ker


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
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P)
    (hST : ∀ Q : ST, Q.1 ≠ P ∧ Q.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P) (i : ℕ) :
    Nat.card (d.heckeSet P.asIdeal i) = gaussBin (Nat.card (𝓞 E ⧸ P.asIdeal)) n i := by
  obtain ⟨ρ, hρs, hρk⟩ := exists_redLat d.2.lat (conjPrime₂ P)
  have hker : ∀ N' : Submodule (𝓞 E) (Sp E n), IsHeckeNbr P.asIdeal i d.1.N N' →
      LinearMap.ker ρ ≤ (N' ⊓ d.1.N).comap d.1.N.subtype := by
    intro N' h
    rw [hρk]
    exact Submodule.comap_mono (le_inf ((isHeckeNbr_iff P i _ _).1 h).2.1 Submodule.smul_le_right)
  let F : d.heckeSet P.asIdeal i → {W : Submodule (𝓞 E) (Fin n → 𝓞 E ⧸ (conjPrime₂ P).asIdeal) //
      Nonempty (((Fin n → 𝓞 E ⧸ (conjPrime₂ P).asIdeal) ⧸ W) ≃ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ (conjPrime₂ P).asIdeal))} :=
    fun d' => ⟨((d'.1.1.N ⊓ d.1.N).comap d.1.N.subtype).map ρ, by
      obtain ⟨φ⟩ := ((isHeckeNbr_iff P i _ _).1 d'.2.1).2.2
      exact ⟨(quotMapSurj ρ hρs _ (hker _ d'.2.1)).symm.trans φ⟩⟩
  have hinj : Function.Injective F := by
    intro d1 d2 h
    have h1 : ((d1.1.1.N ⊓ d.1.N).comap d.1.N.subtype).map ρ =
        ((d2.1.1.N ⊓ d.1.N).comap d.1.N.subtype).map ρ := congrArg Subtype.val h
    have h2 := congrArg (Submodule.comap ρ) h1
    rw [Submodule.comap_map_eq, Submodule.comap_map_eq, sup_eq_left.2 (hker _ d1.2.1),
      sup_eq_left.2 (hker _ d2.2.1)] at h2
    have h3 := congrArg (Submodule.map d.1.N.subtype) h2
    rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.2 inf_le_right,
      inf_eq_right.2 inf_le_right] at h3
    have hN : d1.1.1.N = d2.1.1.N := by
      rw [d1.2.1.eq_glue d.2.lat d.2.uni d1.1.2.uni P hne, d2.2.1.eq_glue d.2.lat d.2.uni d2.1.2.uni P hne, h3]
    exact Subtype.ext (Subtype.ext (Deco.ext hN (d1.2.2.1.trans d2.2.2.1.symm) (d1.2.2.2.trans d2.2.2.2.symm)))
  have hsurj : Function.Surjective F := by
    rintro ⟨W, ⟨ψ⟩⟩
    let φ : d.1.N →ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ (conjPrime₂ P).asIdeal) := (ψ : _ →ₗ[𝓞 E] _) ∘ₗ W.mkQ ∘ₗ ρ
    have hφ : Function.Surjective φ := ψ.surjective.comp ((Submodule.mkQ_surjective W).comp hρs)
    have hkφ : LinearMap.ker φ = W.comap ρ := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_comp, Submodule.comap_bot, Submodule.ker_mkQ]
    obtain ⟨N', hl, hu, hnb, hsame, hinf⟩ := exists_heckeNbr_ker d.2.lat d.2.uni P hne φ hφ
    refine ⟨⟨⟨{ N := N', f := d.1.f, be := d.1.be },
      d.2.replN hl hu (fun Q => hsame Q.1 (hST Q).1 (hST Q).2) (fun w => hsame w.1 (hSG w).1 (hSG w).2)⟩,
      hnb, rfl, rfl⟩, Subtype.ext ?_⟩
    change ((N' ⊓ d.1.N).comap d.1.N.subtype).map ρ = W
    rw [hinf, Submodule.comap_map_eq_of_injective d.1.N.injective_subtype, hkφ,
      Submodule.map_comap_eq_of_surjective hρs]
  rw [Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)]
  have := (conjPrime₂ P).isMaximal
  let _ := Ideal.Quotient.field (conjPrime₂ P).asIdeal
  have : Finite (𝓞 E ⧸ (conjPrime₂ P).asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ (conjPrime₂ P).ne_bot
  let _ : Fintype (𝓞 E ⧸ (conjPrime₂ P).asIdeal) := Fintype.ofFinite _
  rw [card_quot_iso (R := 𝓞 E) (k := 𝓞 E ⧸ (conjPrime₂ P).asIdeal) Ideal.Quotient.mk_surjective i, finrank_fin_fun,
    ← Nat.card_eq_fintype_card, card_quot_conjP]
end DecoSet
end Formalism.L2.Col
