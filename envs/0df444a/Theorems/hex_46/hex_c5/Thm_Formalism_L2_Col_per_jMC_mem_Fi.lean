-- Prove2me | Theorems.hex_46.hex_c5.Thm_Formalism_L2_Col_per_jMC_mem_Fi
-- name    : Formalism.L2.Col.per_jMC_mem_Fi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:16:22.324982+00:00
-- url     : https://prove2.me/theorems/46c5e56e-a4b3-5b11-80af-3a6f86a9bd26
-- title:
--   Col: per j MC mem Fi
-- statement:
--   The Col construction uses the per j MC mem Fi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L246-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedPer.lean#L246-L248

import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
import Definitions.hex_b3.hex_4e.Def_Formalism_LocalToGlobal_Columns_RecordInst
import Definitions.hex_ca.hex_6d.Def_Formalism_LocalToGlobal_Columns_TiedPer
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) {SG' : Finset (HeightOneSpectrum (𝓞 X.E))}
  (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
variable (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x)) (hM : (rowGSD W ΛM).Ok)

theorem Formalism.L2.Col.per_jMC_mem_Fi (hX : X.Ok) (z : Fin ((rowGSD W ΛM).hDim hM) → ℂ) :
    jMCL W ΛM σ₀ hσ hM z ∈ (ptEv W ΛM σ₀ hσ).Fi := by sorry
