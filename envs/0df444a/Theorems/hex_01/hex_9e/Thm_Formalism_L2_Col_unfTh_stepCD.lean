-- Prove2me | Theorems.hex_01.hex_9e.Thm_Formalism_L2_Col_unfTh_stepCD
-- name    : Formalism.L2.Col.unfTh_stepCD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:51:46.403483+00:00
-- url     : https://prove2.me/theorems/019e0271-907c-586b-b4b6-73597b9eba6f
-- title:
--   Col: unf Th step CD
-- statement:
--   The Col construction uses the unf Th step CD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThHypDeg.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThHypDeg.lean#L120-L134

import Mathlib
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_21.hex_a5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThHypDeg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker MvPolynomial Matrix Module
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem Formalism.L2.Col.unfTh_stepCD (Am : Amb X) (σ₀ : X.K →+* ℂ) (hσ : Am.σ₀ = σ₀) (u : Pr.Word) (hT : 0 < Pr.T u) {i : ℕ} (hi : i < R.m)
    (hV : JetInVVStep W u i (W.lamTrue u (i + 1))) (hsm : Am.ESmooth (R.N i) (R.N (i + 1)))
    (hrat : Am.JetsRatDeg (R.N i) (R.N (i + 1)) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u) (stepDeg W u i))
    (N : Submodule (𝓞 X.E) (Sp X.E (R.N i))) (fr : Frs X.E (R.N i) (rowSG Pr sel mu)) (N' : Submodule (𝓞 X.E) (Sp X.E (R.N (i + 1))))
    (fr' : Frs X.E (R.N (i + 1)) (rowSG Pr sel mu)) (hN : IsSdLat N) (hN' : IsSdLat N') (Ξ : HomE X.E (R.N i) (R.N (i + 1)) → X.K)
    (P : VV X.K (W.lamTrue u i)) :
    evV X.emb 1 (W.lamTrue u (i + 1)) σ₀
        (kerOf (stepC W Ch sel mu cst Am u i (W.lamTrue u (i + 1))) (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) N fr N' fr' Ξ P) =
      (σ₀ (scalK Ch sel mu cst i N fr N' fr') * (Am.chiF (R.N i) (R.N (i + 1)) N N')⁻¹) •
        mulFun (fun y' => (dePow σ₀ (R.N (i + 1)) (sDivC W u i) y')⁻¹)
          (unfTh σ₀ Am.cD (Am.thDat (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) N N' Ξ)
            (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) (evV X.emb 1 (W.lamTrue u i) σ₀ P))) := by sorry
