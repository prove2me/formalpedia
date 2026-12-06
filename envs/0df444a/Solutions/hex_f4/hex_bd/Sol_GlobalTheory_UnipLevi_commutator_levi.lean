-- Prove2me | solution 1 for GlobalTheory.UnipLevi.commutator_levi
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:29.459665+00:00
-- url     : https://prove2.me/submissions/51787db4-a923-4a32-9bd4-fe8d71b7ef7d

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_5b.hex_54.Thm_GlobalTheory_UnipLevi_adelic_involution_involutive
import Theorems.hex_57.hex_99.Thm_GlobalTheory_UnipLevi_cT_map_incA
import Theorems.hex_6d.hex_a7.Thm_GlobalTheory_UnipLevi_comm_of
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_UnipLevi_commutator_matrix
import Theorems.hex_a5.hex_cf.Thm_GlobalTheory_UnipLevi_exists_GA
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_UnipLevi_map_form
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_UnipLevi_map_inv_gram
import Theorems.hex_8d.hex_1a.Thm_GlobalTheory_UnipLevi_map_res
import Theorems.hex_86.hex_b2.Thm_GlobalTheory_UnipLevi_mem_NI_of
import Theorems.hex_ae.hex_18.Thm_GlobalTheory_UnipLevi_resolution
import Theorems.hex_f3.hex_76.Thm_GlobalTheory_UnipLevi_scalars_third_half
import Theorems.hex_74.hex_04.Thm_GlobalTheory_UnipLevi_unitary_of
import Theorems.hex_a8.hex_71.Thm_P2M_GlobalTheory_UnipLevi_gram_herm__bae0626eb494
import Theorems.hex_55.hex_81.Thm_P2M_GlobalTheory_UnipLevi_map_form__6f1733b009a6
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
theorem solution : ∀ (D : D7) (V V' : HSp D) (r : ℕ) (C C' : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), IsIsoSplit V V' C B → adj D C * V.gram * C' = 1 → adj D C' * V.gram * C' = 0 → adj D C' * V.gram * B = 0 → ∀ a : GA D V, HMul.hMul (matHom V a).1 (C.map (incA D)) = (2 : AE D) • C.map (incA D) → HMul.hMul (matHom V a).1 (B.map (incA D)) = B.map (incA D) → (2 : AE D) • HMul.hMul (matHom V a).1 (C'.map (incA D)) = C'.map (incA D) → ∀ g : GA D V, HMul.hMul ((matHom V g).1 - 1) (C.map (incA D)) = 0 → HMul.hMul ((Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).map (incA D)) ((matHom V g).1 - 1) = 0 → (∀ x : Fin V.rank → D.host.E, (Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).mulVec x = 0 → ∃ y : Fin r → AE D, ((matHom V g).1 - 1).mulVec (fun i => incA D (x i)) = (C.map (incA D)).mulVec y) → ∃ m : GA D V, m ∈ NI V C ∧ g = a * m * a⁻¹ * m⁻¹ := by
  intro D V V' r C C' B hsp hcc' hc'c' hc'b a ha1 ha2 ha3 g hg1 hg2 hg3
  classical
  have hσ : ∀ x : D.host.E, (D.sp.cm.sig : D.host.E →+* D.host.E) ((D.sp.cm.sig : D.host.E →+* D.host.E) x) = x :=
    fun x => star_star x
  have hdet' : IsUnit V'.gram.det := (Formalism.L2.Theta.gram_det_ne V').isUnit
  have hcc : cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram * C = 0 := hsp.frame.2.2
  have hcc'' : cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram * C' = 1 := hcc'
  have hc'c'' : cT (D.sp.cm.sig : D.host.E →+* D.host.E) C' * V.gram * C' = 0 := hc'c'
  have hres := resolution _ hσ V.gram (gram_herm' V) C C' B V'.gram V'.gram⁻¹ (Matrix.nonsing_inv_mul _ hdet') hsp.rank
    hcc hcc' hc'c' hc'b hsp.orth hsp.isom
  have hGhR : cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig) (V.gram.map (incA D)) = V.gram.map (incA D) := by
    rw [cT_map_incA, gram_herm']
  have hccR := map_form C V.gram C
  rw [hcc, Matrix.map_zero _ (map_zero _)] at hccR
  have hcc'R := map_form C V.gram C'
  rw [hcc'', Matrix.map_one _ (map_zero _) (map_one _)] at hcc'R
  have hc'c'R := map_form C' V.gram C'
  rw [hc'c'', Matrix.map_zero _ (map_zero _)] at hc'c'R
  have hresR := map_res C C' B _ V.gram hres
  have hcνR := hg2
  rw [← map_form'] at hcνR
  have hx : ∀ j, (cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram).mulVec (fun i => B i j) = 0 := fun j => by
    funext i
    have := congrFun (congrFun hsp.orth i) j
    simpa [adj, Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  choose y hy using fun j => hg3 (fun i => B i j) (hx j)
  have hνbR : HMul.hMul ((matHom V g).1 - 1) (B.map (incA D)) =
      HMul.hMul (C.map (incA D)) (Matrix.of (fun (i : Fin r) (j : Fin V'.rank) => y j i)) := by
    ext i j
    have := congrFun (hy j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
  have hunR := unitary_of V g
  rw [← add_sub_cancel (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) (matHom V g).1] at hunR
  obtain ⟨h3, h2, hst3⟩ := scalars_third_half (D := D)
  obtain ⟨M, Mi, Ai, Z, hMMi, hMiM, hAAi, hMG, hMc, hcM, hMx, hcomm⟩ :=
    commutator_matrix (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF D.host.F) D.sp.cm.sig) adelic_involution_involutive _ _ h3 hst3 h2 (C.map (incA D))
      (C'.map (incA D)) (B.map (incA D)) _ (V.gram.map (incA D)) (V.gram⁻¹.map (incA D)) (map_inv_gram V).1
      (map_inv_gram V).2 hGhR hccR hcc'R hc'c'R hresR (matHom V a).1 ha1 ha2 ha3 ((matHom V g).1 - 1) _ hg1 hcνR
      hνbR hunR
  obtain ⟨m, hm⟩ := exists_GA V M Mi hMMi hMiM hMG
  exact ⟨m, mem_NI_of V C m M hm Z hMc hcM hMx, comm_of V a m g M Mi Ai hm hMMi hAAi hcomm⟩
