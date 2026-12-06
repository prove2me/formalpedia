-- Prove2me | solution 1 for GlobalTheory.DatumMove.exists_unitary_moving
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:42:37.276029+00:00
-- url     : https://prove2.me/submissions/2a26eb67-e118-468f-bee9-f98b1949ea6f

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_fe.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsEqSumIndicatorOfRightInvariant
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjectiveOfFg
import Definitions.hex_3e.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_ZeroNotAdmissibleOfRankPos
import Definitions.hex_db.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_UnimodularStandardLattice
import Definitions.hex_ca.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixDetNotMem
import Theorems.hex_37.hex_3c.Thm_GlobalTheory_DatumMove_bar_mem_Mfr
import Theorems.hex_92.hex_3d.Thm_GlobalTheory_DatumMove_exists_matrix_inv_mod
import Theorems.hex_e3.hex_65.Thm_GlobalTheory_DatumMove_exists_unitary_mod
import Theorems.hex_b6.hex_4b.Thm_GlobalTheory_DatumMove_exists_unitary_of_mod
import Theorems.hex_4a.hex_9b.Thm_GlobalTheory_DatumMove_levMoves_eq
import Theorems.hex_19.hex_61.Thm_GlobalTheory_DatumMove_level_mem_Mfr
import Theorems.hex_cb.hex_4c.Thm_GlobalTheory_DatumMove_phiHat_indPhi
import Theorems.hex_d4.hex_69.Thm_GlobalTheory_LevelPairing_bar_bar
import Theorems.hex_10.hex_df.Thm_GlobalTheory_LevelPairing_levRep_mk
import Theorems.hex_68.hex_2c.Thm_GlobalTheory_LevelPairing_pairL_congr
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_LevelPairing_zpow_congr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Matrix
open GlobalTheory GlobalTheory.DatumMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open GlobalTheory.RepTrivial GlobalTheory.LevelPairing
variable {H : Host E} {Dw : Datum H} {l : Level H}
theorem solution (c : Coeff l) {bad : ℕ} (hbad : 0 < bad) (x0 x1 : Fin n → LevQc Dw l)
    (h0 : Submodule.span (𝓞 E) (Set.range x0) = ⊤) (h1 : Submodule.span (𝓞 E) (Set.range x1) = ⊤) :
    ∃ γ : Matrix (Fin n) (Fin n) E, IsUnitaryM γ ∧ (actLat γ ⟨stdLat E n⟩).TrivAt bad ∧
      (actLat γ ⟨stdLat E n⟩).TrivAt l.M ∧
      ∀ q q', LevMoves γ q q' → phiHat c (indPhi c x1) q' = phiHat c (indPhi c x0) q := by
  classical
  have hne : Mfr l ≠ ⊥ := by
    intro h
    have h2 := level_mem_Mfr (l := l)
    rw [h, Ideal.mem_bot] at h2
    have h3 := l.three_le
    have h4 : (l.M : ℕ) = 0 := by exact_mod_cast h2
    omega
  have hfin : {P : Ideal (𝓞 E) | P.IsMaximal ∧ Mfr l ≤ P}.Finite := by
    haveI : Finite (𝓞 E ⧸ Mfr l) := by
      first
        | exact Ideal.finiteQuotientOfFreeOfNeBot _ hne
        | infer_instance
    haveI : Finite (Ideal (𝓞 E ⧸ Mfr l)) := Finite.of_injective _ SetLike.coe_injective
    refine Set.Finite.of_finite_image (f := fun P => P.map (Ideal.Quotient.mk (Mfr l))) (Set.toFinite _) ?_
    intro P hP Q hQ hPQ
    have := congrArg (Ideal.comap (Ideal.Quotient.mk (Mfr l))) hPQ
    simp only at this
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 hP.2, sup_eq_left.2 hQ.2] at this
    exact this
  obtain ⟨g, g', hgg', hg⟩ := exists_matrix_inv_mod (Mfr l) hfin x0 x1 h0 h1
  obtain ⟨B, hB1, hB2⟩ := exists_unitary_mod (H := H) (l := l) g g' hgg'
  obtain ⟨γ, hγ, hbad', hM', hcong⟩ := exists_unitary_of_mod H (by have := l.three_le; omega) hbad B hB1
  refine ⟨γ, hγ, hbad', hM', fun q q' hmv => ?_⟩
  rw [phiHat_indPhi, phiHat_indPhi]
  apply zpow_congr
  have hLq : ∀ z : LevQ Dw l, Submodule.Quotient.mk (levRep z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.eq _).2 (levRep_mk x)
  have hQc : ∀ z : LevQc Dw l, Submodule.Quotient.mk (qRep z) = z := by
    intro z
    unfold qRep
    first
      | exact Classical.choose_spec (Submodule.Quotient.mk_surjective _ z)
      | exact Classical.choose_spec (Submodule.mkQ_surjective _ z)
      | (generalize_proofs _ hp; simpa using Classical.choose_spec hp)
      | (generalize_proofs _ _ hp; simpa using Classical.choose_spec hp)
  set X1 : Fin n → Dw.La := fun b => qRep (x1 b) with hX1
  set X0 : Fin n → Dw.La := fun b => qRep (x0 b) with hX0
  set Y : Fin n → Dw.La := fun b => levRep (q b) with hY
  set Y' : Fin n → Dw.La := fun b => levRep (q' b) with hY'
  let Y'' : Fin n → Dw.La := fun b => ∑ j, B b j • Y j
  let X2 : Fin n → Dw.La := fun j => ∑ b, H.bar (B b j) • X1 b
  have stepA : (l.M : ℤ) ∣ pairL (l := l) X1 Y' - pairL (l := l) X1 Y'' := by
    apply pairL_congr
    · intro b
      simp
    · intro b
      rw [← Submodule.Quotient.eq]
      show Submodule.Quotient.mk (levRep (q' b)) = Submodule.Quotient.mk (∑ j, B b j • levRep (q j))
      rw [hLq, levMoves_eq hcong hmv b, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hLq]
  have stepB : pairL (l := l) X1 Y'' = pairL (l := l) X2 Y := by
    simp only [pairL, Y'', X2, Finset.smul_sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Dw.adj, bar_bar, smul_comm (cSep l) (B b j)]
  have stepC : (l.M : ℤ) ∣ pairL (l := l) X2 Y - pairL (l := l) X0 Y := by
    apply pairL_congr
    · intro j
      rw [← Submodule.Quotient.eq]
      show Submodule.Quotient.mk (∑ b, H.bar (B b j) • qRep (x1 b)) = Submodule.Quotient.mk (qRep (x0 j))
      rw [hQc, hg j, ← Submodule.mkQ_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, Submodule.mkQ_apply, hQc, ← sub_eq_zero, ← sub_smul]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x1 b)
      rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      apply Submodule.smul_mem_smul _ Submodule.mem_top
      have := bar_mem_Mfr (H := H) (l := l) (hB2 b j)
      rwa [map_sub, bar_bar] at this
    · intro b
      simp
  rw [show pairL (l := l) X1 Y' - pairL (l := l) X0 Y =
    (pairL (l := l) X1 Y' - pairL (l := l) X1 Y'') + (pairL (l := l) X2 Y - pairL (l := l) X0 Y) by
      rw [stepB]; ring]
  exact dvd_add stepA stepC
