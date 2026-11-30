-- Prove2me | solution 1 for Formalism.L2.Col.vl_exists_of_mem_intSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:13:37.399058+00:00
-- url     : https://prove2.me/submissions/37120690-99b8-4f89-8fac-f4f9de0d1c5b

import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Theorems.hex_52.hex_02.Thm_Formalism_L2_Col_vl_mem_intW_iff
import Theorems.hex_21.hex_a6.Thm_Formalism_L2_Col_vl_map_smul_ten
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_81.hex_af.Thm_Formalism_L2_DIV_nb_delStd_eq
import Theorems.hex_4d.hex_75.Thm_Formalism_L2_DIV_nb_map_delSq
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul
import Theorems.hex_18.hex_1b.Thm_Formalism_L2_DIV_nb_tensorLat_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] [NumberField K] (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {ι : Type} [Fintype ι] {n : ℕ} (s : K →+* ℂ)
include hval
namespace Formalism.L2.Col
theorem _root_.solution (w : Pl.Pl) (lam lam' : ι → DomWeight n) (hn : ∀ τ, (lam τ).natW = (lam' τ).natW)
    {P : MvPolynomial (ι × Fin n × Fin n) ℂ} (hP : P ∈ vlIntSpan s Pl w lam') :
    ∃ G ∈ localization₂ (pw w).asIdeal (delStd K lam), MvPolynomial.map s G = P := by
  induction hP using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨r, f, hr, hf, rfl⟩ := hP
    refine ⟨r • Formalism.L2.DIV.ten fun τ => MvPolynomial.map (Int.castRingHom K) (f τ), ?_, vl_map_smul_ten s r f⟩
    have hT : (Formalism.L2.DIV.ten fun τ => MvPolynomial.map (Int.castRingHom K) (f τ)) ∈ delStd K lam := by
      rw [nb_delStd_eq, ← nb_tensorLat_span]
      refine Submodule.subset_span ⟨_, fun τ => ?_, rfl⟩
      have h1 : MvPolynomial.map (Int.castRingHom K) (f τ) ∈
          (delSq ℤ n (lam' τ)).map (MvPolynomial.mapAlgHom (σ := Fin n × Fin n) (Algebra.ofId ℤ K)).toLinearMap :=
        ⟨f τ, hf τ, rfl⟩
      rw [nb_map_delSq ℤ, ← hn τ] at h1
      exact Submodule.span_le_restrictScalars ℤ (𝓞 K) _ h1
    obtain ⟨t, ht, hta⟩ := (vl_mem_intW_iff Pl pw hval w r).1 hr
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 hta
    refine ⟨t, ht, ?_⟩
    have e : t • r • (Formalism.L2.DIV.ten fun τ => MvPolynomial.map (Int.castRingHom K) (f τ)) =
        a • (Formalism.L2.DIV.ten fun τ => MvPolynomial.map (Int.castRingHom K) (f τ)) := by
      have h2 : algebraMap (𝓞 K) K t * r = algebraMap (𝓞 K) K a := by rw [ha, Algebra.smul_def]
      rw [nb_osmul t, smul_smul, h2, ← nb_osmul]
    show t • r • (Formalism.L2.DIV.ten fun τ => MvPolynomial.map (Int.castRingHom K) (f τ)) ∈ delStd K lam
    rw [e]
    exact Submodule.smul_mem _ _ hT
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨G', hG', rfl⟩ := hy
    exact ⟨G + G', add_mem hG hG', map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨-G, neg_mem hG, map_neg _ _⟩
end Formalism.L2.Col
