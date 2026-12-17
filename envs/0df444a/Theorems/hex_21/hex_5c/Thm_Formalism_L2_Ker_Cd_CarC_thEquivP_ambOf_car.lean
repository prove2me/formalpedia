-- Prove2me | Theorems.hex_21.hex_5c.Thm_Formalism_L2_Ker_Cd_CarC_thEquivP_ambOf_car
-- name    : Formalism.L2.Ker.Cd.CarC.thEquivP_ambOf_car
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:31.015038+00:00
-- url     : https://prove2.me/theorems/215c3ffb-d6ca-5fea-aa84-4a11e2a14a2e
-- title:
--   Car C: th Equiv P amb Of car
-- statement:
--   The Car C construction uses the th Equiv P amb Of car property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkEqcar.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RkEqcar.lean#L54-L68

import Mathlib
import Definitions.hex_4e.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPAmbOfTiesD
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_79.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkThindEq
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_a2.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkEqcar
import Theorems.hex_ec.hex_13.Thm_Formalism_G_LogP_hX1
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.CarC
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {u : Pr.Word} {m2 : ℕ}
  {D : Car} (s : Cd.Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ) (χ : Cd.TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ)

theorem Formalism.L2.Ker.Cd.CarC.thEquivP_ambOf_car (hok : s.Ok) (hcc : Cd.TaylorLogMetric.IsCurveIdeal D cc) (hδ : Cd.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : Cd.TaylorLogMetric.IsChi D χ)
    (hX : X.Ok) (hX1 : X.AbelianUnramifiedExtensionConditions) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : W.Ok) (hsel : IsSel X sel)
    (hg0 : XiOffG Pr ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (Gc : ChGlob X R.m)
    {eta : Formalism.L2.Host.HChar X.E} (hT : Ch.Tied Gc.σ₀ (fun j τ => (W.row τ).e j) Gc.mu0 eta) (hWe : Ch.WeilTied Gc.σ₀ Gc.xi0)
    (hval : ∀ (j : Fin R.m) (w : HeightOneSpectrum (𝓞 X.E)), w ∈ Pr.vGs → ∃ y : X.K, Gc.σ₀ y = ((((Gc.mu0 j).locK w (ciQU w)) : ℂˣ) : ℂ)⁻¹)
    (hm : R.m = m2 + 2) (e : ℕ → X.Tau → ℤ) (he : ∀ i (hi : i < R.m) τ, (e i τ : ℚ) = (W.row τ).e ⟨i, hi⟩)
    (hLa : ∀ i j, (Cd.ambOf s B χ cD : Amb X).LaHyp (R.N i) (R.N j) (Sall sel (mu0 X.F X.E X.K S) u))
    (hRat : ∀ i, i < R.m → (Cd.ambOf s B χ cD : Amb X).JetsRatDeg (R.N i) (R.N (i + 1)) (Sall sel (mu0 X.F X.E X.K S) u)
      (cAof sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S Gc) * cBof sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S Gc) u) (stepDeg W u i)) :
    ∀ i, i < R.m → ThEquivP (stepT W Ch sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S Gc) (Cd.ambOf s B χ cD) u i (W.lamTrue u (i + 1)))
      (Sall sel (mu0 X.F X.E X.K S) u) (cAof sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S Gc) * cBof sel (mu0 X.F X.E X.K S) (ookCstR Ch sel S Gc) u)
      (colValF W sel (mu0 X.F X.E X.K S) u i).rho (colValF W sel (mu0 X.F X.E X.K S) u (i + 1)).rho := by sorry
