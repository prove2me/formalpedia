-- Prove2me | solution 1 for GlobalTheory.Cartier.SecPowLoc.exists_pow_regularAt_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:13.015976+00:00
-- url     : https://prove2.me/submissions/1604251d-f385-452f-89eb-46c57685c0f7

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsLocallyGeneratedAffine
import Theorems.hex_fb.hex_77.Thm_GlobalTheory_Cartier_SecPowLoc_fnOf_map
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_a0.hex_fb.Thm_GlobalTheory_Cartier_CartierDiv_algebraMap_top
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.SecPowLoc
namespace GlobalTheory.Cartier.SecPowLoc
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (D : CartierDiv X)
    (f : X.functionField) (t : Γ(X, ⊤)) (hf : ∀ z ∈ X.basicOpen t, D.RegularAt z f)
    (W : X.Opens) (hW : IsAffineOpen W) (g : X.functionFieldˣ) (hg : ∀ z ∈ W, D.IsEqn z g)
    {y : X} (hy : y ∈ W) (ht : genericPoint X ∈ X.basicOpen t) :
    ∃ n : ℕ, ∀ z ∈ W, D.RegularAt z (t ^ n • f) := by
  set t' : Γ(X, W) := X.presheaf.map (homOfLE le_top).op t
  have hB : X.basicOpen t' = W ⊓ X.basicOpen t := X.basicOpen_res t _
  have hgen : genericPoint X ∈ X.basicOpen t' := hB ▸ memInf (gen_mem hy) ht
  obtain ⟨b, hb⟩ := exists_fnOf_eq (f := f * (g : X.functionField)) hgen fun z hz => by
    rw [hB] at hz
    exact (hg z hz.1).regularAt_iff.1 (hf z hz.2)
  obtain ⟨n, a, ha⟩ := exists_eq_pow_mul_of_isAffineOpen X W hW t' b
  have key : fnOf W (gen_mem hy) a = fnOf ⊤ trivial t ^ n * (f * (g : X.functionField)) := by
    have e := congrArg (fnOf _ hgen) ha
    rw [map_mul, map_pow, hb] at e
    erw [fnOf_map, fnOf_map, fnOf_map] at e
    exact e
  refine ⟨n, fun z hz => (hg z hz).regularAt_iff.2 ?_⟩
  rw [Algebra.smul_def, algebraMap_top, map_pow, mul_assoc, ← key]
  exact regAt_fnOf hz _ a
end GlobalTheory.Cartier.SecPowLoc
