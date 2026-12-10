-- Prove2me | solution 1 for Formalism.L2.Ker.phiQ_lawG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:22:24.997214+00:00
-- url     : https://prove2.me/submissions/fa270b0b-ff87-46b8-bf47-5c2203373f38

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_8a.hex_9e.Thm_Formalism_L2_Ker_phiQ_eqG
import Theorems.hex_6f.hex_e7.Thm_Formalism_L2_Ker_jq_LLzG
import Theorems.hex_d2.hex_df.Thm_Formalism_L2_Ker_redMQ_inv_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_eb.hex_86.Thm_Formalism_L2_Ker_glint_int
import Theorems.hex_94.hex_a3.Thm_Formalism_L2_Ker_intM_sandwich
import Theorems.hex_16.hex_34.Thm_Formalism_L2_Ker_phiZ_law
import Theorems.hex_a4.hex_cb.Thm_Formalism_L2_Ker_redMQ_mul_inv
import Theorems.hex_39.hex_56.Thm_Formalism_L2_Ker_redMQ_sandwich
import Theorems.hex_31.hex_ce.Thm_Formalism_L2_Ker_redV_map
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {K : Type} [Field K]
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    (k₀ r c' n' c n kj' kj : ℕ) (h' : k₀ ≤ n') (h : k₀ ≤ n) (hk' : k₀ ≤ kj') (hk : k₀ ≤ kj) (e' : kj' + c' = r) (e : kj + c = r)
    (hr' : r ≤ n' + c') (hr : r ≤ n + c)
    {f : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hf : f ∈ LocE.JQ P q kj' n' c') {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ LocE.JQ P q kj n c)
    (y : HomE E (n' + c') (n + c)) :
    LocE.PhiQ q ξ k₀ r c' n' c n (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap) =
      xiZ ξ (((redMQ P g.toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h)).submatrix (Fin.castLE hr) (Fin.castLE hr)).det *
        xiZ ξ (((redMQ P f.toLinearMap).submatrix (fE k₀ c' n' h') (fE k₀ c' n' h')).submatrix (Fin.castLE hr') (Fin.castLE hr')).det *
        LocE.PhiQ q ξ k₀ r c' n' c n y := by
  classical
  have hq0 := ciQ_ne_zero hu
  have hfG : f ∈ GLint E (n' + c') P := hf.1
  have hgG : g ∈ GLint E (n + c) P := hg.1
  have lA := jq_LLzG hq hq0 h hk hg
  have lAi := jq_LLzG hq hq0 h hk ((LocE.JQ P q kj n c).inv_mem hg)
  have lB := jq_LLzG hq hq0 h' hk' hf
  have lBi := jq_LLzG hq hq0 h' hk' ((LocE.JQ P q kj' n' c').inv_mem hf)
  rw [e] at lA lAi
  rw [e'] at lB lBi
  have h1 : (redMQ P (g⁻¹ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)).toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h) *
      (redMQ P g.toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h) = 1 := by
    rw [Matrix.submatrix_mul_equiv, redMQ_mul_inv P hgG, Matrix.submatrix_one_equiv]
  have h2 : (redMQ P f.toLinearMap).submatrix (fE k₀ c' n' h') (fE k₀ c' n' h') *
      (redMQ P (f⁻¹ : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')).toLinearMap).submatrix (fE k₀ c' n' h') (fE k₀ c' n' h') = 1 := by
    rw [Matrix.submatrix_mul_equiv, redMQ_inv_mul hfG, Matrix.submatrix_one_equiv]
  rw [phiQ_eqG hq hu ξ k₀ r c' n' c n h' h hr' hr, phiQ_eqG hq hu ξ k₀ r c' n' c n h' h hr' hr]
  split_ifs with k1 k2 k2
  · have es := redMQ_sandwich P hfG g (redMQ P g.toLinearMap) (fun v hv => redV_map P g.toLinearMap (glint_int P hgG) hv) y k2
    have es2 : (redMQ P (g.toLinearMap ∘ₗ y ∘ₗ f.toLinearMap)).submatrix (fE k₀ c n h) (fE k₀ c' n' h') =
        (redMQ P g.toLinearMap).submatrix (fE k₀ c n h) (fE k₀ c n h) * (redMQ P y).submatrix (fE k₀ c n h) (fE k₀ c' n' h') *
          (redMQ P f.toLinearMap).submatrix (fE k₀ c' n' h') (fE k₀ c' n' h') := by
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, es]
    rw [es2]
    exact phiZ_law ξ hr hr' _ _ _ _ lA lAi lB lBi h1 h2 _
  · exact absurd ((intM_sandwich P hfG hgG y).1 k1) k2
  · exact absurd ((intM_sandwich P hfG hgG y).2 k2) k1
  · rw [mul_zero]
end Formalism.L2.Ker
