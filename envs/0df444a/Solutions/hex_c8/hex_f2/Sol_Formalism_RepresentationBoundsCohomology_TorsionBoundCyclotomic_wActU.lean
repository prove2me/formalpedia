-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wActU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:21:40.810742+00:00
-- url     : https://prove2.me/submissions/0ae7cb3e-8d5f-4237-8ca1-77834589a357

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
import Theorems.hex_98.hex_49.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_map_smul_hom
import Theorems.hex_18.hex_8d.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_pow_nzd
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatWActU := by
  intro ℓ _ As AA WC OC _ _ _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ x M0 h0 W ϑ A g gA τ u hι hal hA hg hϑ hx
    hnz
  set R : Matrix (Fin r) (Fin r) AA := (ρ (inc g) : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] AA)
    with hR
  have hRι : R.map ι = (ρ (inc g) : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] WC) := by
    ext i j; simp [hR, hal]
  have h1 : (A.map gA).map ι = (A.map ι).map (act g) := by
    ext i j; simp [hg]
  have h2 : (A.map ι).map (act g) = (ι (gA (jA x))) ^ M0 • W.Xx.map (act g) := by
    rw [hA]
    ext i j
    simp [hg]

  have h3 : (jA x) ^ M0 • (A.map gA * R) = (gA (jA x)) ^ M0 • ((W.Gm g).map jA * A) := by
    have hinj : Function.Injective (fun M : Matrix (Fin r) (Fin r) AA => M.map ι) := by
      intro M N h
      ext i j
      exact hι (congrFun (congrFun h i) j)
    apply hinj
    show ((jA x) ^ M0 • (A.map gA * R)).map ι = ((gA (jA x)) ^ M0 • ((W.Gm g).map jA * A)).map ι
    rw [map_smul_hom, map_smul_hom, Matrix.map_mul, Matrix.map_mul, h1, h2, hRι, Matrix.smul_mul, W.W2, hA,
      Matrix.mul_smul, map_pow, map_pow, smul_comm]
  have h4 := congrArg (fun M : Matrix (Fin r) (Fin r) AA => M.map ϑ) h3
  simp only [map_smul_hom, Matrix.map_mul, map_pow, hϑ, hx] at h4
  have h5 : (A.map gA).map ϑ = (A.map ϑ).map τ := by
    ext i j; simp [hϑ]
  rw [h5] at h4
  have h7 : ((u ^ M0 • W.Gm g).map jA).map ϑ * A.map ϑ
      = (ϑ (jA u)) ^ M0 • (((W.Gm g).map jA).map ϑ * A.map ϑ) := by
    rw [map_smul_hom, map_smul_hom, Matrix.smul_mul, map_pow, map_pow]
  rw [h7]
  ext i j
  have h6 := congrFun (congrFun h4 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h6 ⊢
  refine sub_eq_zero.1 (pow_nzd hnz M0 _ ?_)
  rw [mul_sub, h6, mul_pow]
  ring
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
