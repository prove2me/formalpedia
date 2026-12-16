-- Prove2me | Theorems.hex_0a.hex_20.Thm_GlobalTheory_T_iwasawa_decomp_nonsplit_place
-- name    : GlobalTheory.T.iwasawa_decomp_nonsplit_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:19:56.89663+00:00
-- url     : https://prove2.me/theorems/0a20d4a9-18e5-52c6-8f61-470b460c5d1c
-- title:
--   T: iwasawa decomp nonsplit place
-- statement:
--   The T construction uses the iwasawa decomp nonsplit place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompNonsplitPlaceStatement.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompNonsplitPlaceStatement.lean#L11-L17

import Mathlib
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompNonsplitPlace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_e4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompNonsplitPlaceStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iwasawa_decomp_nonsplit_place : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ →
    W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ v : Pl F, IsEmpty (E →ₐ[F] Fv F v) →
    ∀ h ∈ UAt σ W (evFin F v), ∃ (n m k : UA σ W.J) (t : (AE F E)ˣ) (h₁ : UA σ W₁.J), n ∈ unip σ W H' ∧
      n ∈ UAt σ W (evFin F v) ∧ m ∈ UAt σ W (evFin F v) ∧ h₁ ∈ UAt σ W₁ (evFin F v) ∧ IsLevi H' t h₁ m ∧
      k ∈ KAt σ W v ∧ h = n * m * k := by sorry
