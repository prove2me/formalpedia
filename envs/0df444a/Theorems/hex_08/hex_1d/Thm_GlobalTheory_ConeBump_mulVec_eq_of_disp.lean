-- Prove2me | Theorems.hex_08.hex_1d.Thm_GlobalTheory_ConeBump_mulVec_eq_of_disp
-- name    : GlobalTheory.ConeBump.mulVec_eq_of_disp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:53:14.824575+00:00
-- url     : https://prove2.me/theorems/081d420d-46ce-58bf-85c6-2159f284cf2f
-- title:
--   Cone Bump: mul Vec eq of disp
-- statement:
--   The Cone Bump construction uses the mul Vec eq of disp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermAdaptedCompactOpenVolume.lean#L38-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermAdaptedCompactOpenVolume.lean#L38-L64

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_c4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelePowerIntegrableCompact
import Definitions.hex_fd.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermAdaptedCompactOpenVolume
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ConeBump
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ConeBump.mulVec_eq_of_disp {σ : E →ₐ[F] E} {n : ℕ} {X : Spc F E n} (v : Pl F) (x₀ : Fin n → E)
    {k : UA σ X.J} (hk : k ∈ UAt σ X (evFin F v)) {l : (AE F E)ˣ} (hl : l ∈ idelesAt E (evFin F v))
    (h : disp v x₀ k l = 0) : mat k *ᵥ incV F x₀ = (l : AE F E) • incV F x₀ := by sorry
