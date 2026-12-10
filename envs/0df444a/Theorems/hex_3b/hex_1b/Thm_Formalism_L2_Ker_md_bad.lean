-- Prove2me | Theorems.hex_3b.hex_1b.Thm_Formalism_L2_Ker_md_bad
-- name    : Formalism.L2.Ker.md_bad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:04:57.672388+00:00
-- url     : https://prove2.me/theorems/3b1bbce4-14f9-5f4a-adab-78fe6c69e4c7
-- title:
--   Ker: md bad
-- statement:
--   The Ker construction uses the md bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures.lean#L279-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures.lean#L279-L360

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
import Definitions.hex_bb.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistValueAtUniformizer
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_5d.hex_87.Def_Formalism_LocalToGlobal_Columns_DetChrJoint
import Definitions.hex_13.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host
open Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S}

theorem Formalism.L2.Ker.md_bad (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) {σ₀ : X.K →+* ℂ} {e : X.Tau → ℚ} {j : Fin R.m} {χ : HChar X.E}
    (hχ : IsMu0 Ch σ₀ e j χ) {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∈ rowSG Pr sel mu)
    (hq2 : ((Col.qOf P : ℕ) : 𝓞 X.E) ∉ P.asIdeal ^ 2) {v : HeightOneSpectrum (𝓞 X.F)} (hv : P.asIdeal.under (𝓞 X.F) = v.asIdeal)
    (x qu : X.Eˣ) (hqu : (qu : X.E) = ((Col.qOf P : ℕ) : X.E)) :
    ∃ (c : X.Eˣ) (c₀ : 𝓞 X.E), (c : X.E) = (c₀ : X.E) ∧
      Ideal.Quotient.mk P.asIdeal c₀ = redP P (((x : X.E) / star (x : X.E)) / ((Col.qOf P : ℕ) : X.E) ^ LocE.vP P (Col.qOf P) ((x : X.E) / star (x : X.E))) ∧
      c₀ - 1 ∈ (conjPrime₂ P).asIdeal ∧ P.valuation X.E (c : X.E) = 1 ∧
      muLam σ₀ χ (mu : Chr X.F X.E X.K) v x =
        (χ.locK P qu * Units.map σ₀.toMonoidHom (qVal (mu : Chr X.F X.E X.K) P)) ^ LocE.vP P (Col.qOf P) ((x : X.E) / star (x : X.E)) *
          (χ.locK P c * Units.map σ₀.toMonoidHom (lamX (mu : Chr X.F X.E X.K) v c)) := by sorry
