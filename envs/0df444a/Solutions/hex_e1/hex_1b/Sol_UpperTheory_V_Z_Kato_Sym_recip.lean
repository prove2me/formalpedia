-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.recip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:50:59.111611+00:00
-- url     : https://prove2.me/submissions/08f9a268-95f2-445f-b31c-7edf07c794ef

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_60.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_Recip
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_d7.hex_aa.Thm_GlobalTheory_specialLinearGroup_map_intCast_zmod_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym
namespace UpperTheory.V.Z.Kato.Sym
theorem _root_.solution :
    UpperTheory.V.Z.Kato.Sym.Recip := by
  classical
  intro Ω _ _ _ ε X s γ S
  choose L hL hLf using X.level
  set M : ℕ := ∏ f ∈ S, L f with hMdef
  have hM : 0 < M := Finset.prod_pos fun f _ => hL f
  have hfix : ∀ f ∈ S, ∀ δ ∈ CongruenceSubgroup.Gamma M, X.sl (ofSL δ) f = f := by
    intro f hf δ hδ
    apply hLf f δ
    have hd : L f ∣ M := Finset.dvd_prod_of_mem _ hf
    rw [CongruenceSubgroup.Gamma_mem] at hδ ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hδ
    have c1 := congrArg (ZMod.castHom hd (ZMod (L f))) h1
    have c2 := congrArg (ZMod.castHom hd (ZMod (L f))) h2
    have c3 := congrArg (ZMod.castHom hd (ZMod (L f))) h3
    have c4 := congrArg (ZMod.castHom hd (ZMod (L f))) h4
    rw [map_intCast] at c1 c2 c3 c4
    rw [map_one] at c1 c4
    rw [map_zero] at c2 c3
    exact ⟨c1, c2, c3, c4⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : CharZero Ω := algebraRat.charZero Ω
  haveI : NeZero (M : Ω) := ⟨by exact_mod_cast hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω M
  have hex : ∀ t : Ω ≃ₐ[ℚ] Ω, ∃ d : ℕ, t ζ = ζ ^ d := fun t => by
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := t ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    exact ⟨i, hi.symm⟩
  obtain ⟨d, hd⟩ := hex s
  obtain ⟨e, he⟩ := hex s.symm
  have hde : (d : ZMod M) * e = 1 := by
    have h1 : ζ ^ (d * e) = ζ ^ 1 := by
      rw [pow_mul, ← hd, ← map_pow, ← he]; simp
    have h2 := (hζ.isOfFinOrder hM.ne').pow_eq_pow_iff_modEq.mp h1
    rw [← hζ.eq_orderOf] at h2
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
    simpa using this
  have hdet : ((en γ 0 0 : ℤ) : ZMod M) * en γ 1 1 - (en γ 0 1 : ℤ) * (en γ 1 0 : ℤ) = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    have := congrArg (Int.cast : ℤ → ZMod M) h
    simpa [en] using this
  let A : SL(2, ZMod M) := ⟨!![(en γ 0 0 : ℤ), e * (en γ 0 1 : ℤ); d * (en γ 1 0 : ℤ), (en γ 1 1 : ℤ)], by
    rw [Matrix.det_fin_two_of]
    linear_combination hdet - ((en γ 0 1 : ℤ) : ZMod M) * (en γ 1 0 : ℤ) * hde⟩
  obtain ⟨γ', hγ'⟩ := GlobalTheory.specialLinearGroup_map_intCast_zmod_surjective M A
  have hent : ∀ i j, ((en γ' i j : ℤ) : ZMod M) = A.1 i j := fun i j => by
    rw [← hγ']; rfl
  refine ⟨γ', fun f hf => (X.recip M f hM (hfix f hf) ζ hζ s d (by rw [hd, zpow_natCast]) γ' γ ?_).symm⟩
  rw [hent, hent, hent, hent]
  refine ⟨by simp [A], ?_, by simp [A], by simp [A]⟩
  have : A.1 0 1 = e * (en γ 0 1 : ℤ) := by simp [A]
  rw [this]
  push_cast
  linear_combination -((en γ 0 1 : ℤ) : ZMod M) * hde
end UpperTheory.V.Z.Kato.Sym
