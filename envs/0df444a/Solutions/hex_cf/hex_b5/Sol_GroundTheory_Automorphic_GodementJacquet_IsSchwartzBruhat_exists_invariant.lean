-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:40.125268+00:00
-- url     : https://prove2.me/submissions/9f11cbd0-fa8b-4338-b333-5d6625519708

import Mathlib
import Definitions.hex_75.hex_af.Def_GroundTheory_AutomorphicForms_AdmissibleFiniteLength
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Theorems.hex_fe.hex_e5.Thm_GroundTheory_Automorphic_GodementJacquet_mem_valBall_iff_exists
import Theorems.hex_89.hex_0f.Thm_GroundTheory_Automorphic_GodementJacquet_exists_valBall_subset
import Theorems.hex_a7.hex_71.Thm_GroundTheory_Automorphic_GodementJacquet_exists_valBall_of_isCompact
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_f3.hex_df.Thm_GroundTheory_LocalField_valBall_antitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal ValuativeRel Topology Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
namespace IsSchwartzBruhat
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) F → ℂ}
    (hΦ : IsSchwartzBruhat Φ) :
    ∃ r A : ℕ,
      (∀ X Y : Matrix (Fin n) (Fin n) F, (∀ i j, ∃ a ∈ 𝒪[F], Y i j = (uniformizer F : F) ^ r * a) →
        Φ (X + Y) = Φ X) ∧
      (∀ X : Matrix (Fin n) (Fin n) F, Φ X ≠ 0 → ∀ i j, (uniformizer F : F) ^ A * X i j ∈ 𝒪[F]) := by
  classical
  obtain ⟨hlc, hcs⟩ := hΦ
  set K := tsupport Φ
  have hK : IsCompact K := hcs

  let L : ℕ → Set (Matrix (Fin n) (Fin n) F) :=
    fun r => {Y | ∀ i j, Y i j ∈ LocalField.valBall F r}
  have hLadd : ∀ r, ∀ Y ∈ L r, ∀ Z ∈ L r, Y + Z ∈ L r := fun r Y hY Z hZ i j =>
    add_mem (hY i j) (hZ i j)
  have hLneg : ∀ r, ∀ Y ∈ L r, -Y ∈ L r := fun r Y hY i j => by
    simpa using neg_mem (hY i j)
  have hLanti : ∀ {r r'}, r ≤ r' → L r' ⊆ L r := fun h Y hY i j =>
    LocalField.valBall_antitone (by exact_mod_cast h) (hY i j)
  have hLopen : ∀ r, IsOpen (L r) := fun r => by
    have : L r = ⋂ i, ⋂ j, (fun X : Matrix (Fin n) (Fin n) F => X i j) ⁻¹'
        (LocalField.valBall F (r : ℤ) : Set F) := by
      ext X; simp [L]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (LocalField.isOpen_valBall _).preimage ((continuous_apply j).comp (continuous_apply i))

  let Wr : ℕ → Set (Matrix (Fin n) (Fin n) F) := fun r => {X | ∀ Y ∈ L r, Φ (X + Y) = Φ X}
  have hWopen : ∀ r, IsOpen (Wr r) := by
    intro r
    rw [isOpen_iff_mem_nhds]
    intro X hX
    have hnhds : {Z | Z - X ∈ L r} ∈ 𝓝 X :=
      ((hLopen r).preimage (continuous_id.sub continuous_const)).mem_nhds (by
        show X - X ∈ L r
        rw [sub_self]
        exact fun i j => zero_mem (LocalField.valBall F (r : ℤ)))
    refine Filter.mem_of_superset hnhds fun Z hZ Y hY => ?_
    have h1 := hX (Z - X + Y) (hLadd r _ hZ _ hY)
    have h2 := hX (Z - X) hZ
    rw [show X + (Z - X + Y) = Z + Y by abel, show X + (Z - X) = Z by abel] at *
    rw [h1, h2]
  have hcover : K ⊆ ⋃ r, Wr r := by
    intro X _
    have hmem : (fun Y => X + Y) ⁻¹' (Φ ⁻¹' {Φ X}) ∈ 𝓝 (0 : Matrix (Fin n) (Fin n) F) := by
      refine (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds ?_
      show Φ ⁻¹' {Φ X} ∈ 𝓝 (X + 0)
      rw [add_zero]
      exact (hlc.isOpen_fiber (Φ X)).mem_nhds rfl
    obtain ⟨r, hr⟩ := exists_valBall_subset hmem
    exact Set.mem_iUnion.2 ⟨r, fun Y hY => hr hY⟩
  have hdir : Directed (· ⊆ ·) Wr := by
    intro a b
    refine ⟨max a b, fun X hX Y hY => hX Y (hLanti (le_max_left a b) hY),
      fun X hX Y hY => hX Y (hLanti (le_max_right a b) hY)⟩
  obtain ⟨r, hr⟩ := hK.elim_directed_cover Wr hWopen hcover hdir
  obtain ⟨A, hA⟩ := exists_valBall_of_isCompact hK
  have hϖ : (uniformizer F : F) ≠ 0 := Cartan.uniformizer_ne_zero F
  refine ⟨r, A, fun X Y hY => ?_, fun X hX i j => ?_⟩
  · have hYL : Y ∈ L r := fun i j => mem_valBall_iff_exists.2 (hY i j)
    by_cases hXK : X ∈ K
    · exact hr hXK Y hYL
    by_cases hXYK : X + Y ∈ K
    · have := hr hXYK (-Y) (hLneg r Y hYL)
      rw [add_neg_cancel_right] at this
      exact this.symm
    · rw [image_eq_zero_of_notMem_tsupport hXK, image_eq_zero_of_notMem_tsupport hXYK]
  · have hXK : X ∈ K := subset_tsupport _ hX
    have h1 := hA X hXK i j
    have h2 : (uniformizer F : F) ^ A ∈ LocalField.valBall F (A : ℤ) :=
      (mem_valBall_iff_exists (r := A)).2 ⟨1, one_mem _, by rw [mul_one]⟩
    have := LocalField.mul_mem_valBall h2 h1
    rw [add_neg_cancel] at this
    exact LocalField.mem_valBall_zero_iff.1 this
end IsSchwartzBruhat
end GroundTheory.Automorphic.GodementJacquet
