-- Prove2me | Theorems.hex_41.hex_70.Thm_GlobalTheory_FinFinite_finite_finS
-- name    : GlobalTheory.FinFinite.finite_finS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:20:25.332931+00:00
-- url     : https://prove2.me/theorems/417021bb-e874-5ed8-b76d-0c536f499055
-- title:
--   Fin Finite: finite fin S
-- statement:
--   The Fin Finite construction uses the finite fin S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L42-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeASchwartzTripleSecond.lean#L42-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_32.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBlockVanishing
import Definitions.hex_90.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeASchwartzTripleSecond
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FinFinite
open GlobalTheory.HeisSchA
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.FinFinite.finite_finS (ψ : AddChar (AF F) ℂ) (hψ : Continuous ψ) {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F))
    {P : Type} [TopologicalSpace P] {d s : P → κ → Af F} {d₀ : P → Af F} (hd : Continuous d) (hs : Continuous s)
    (hd₀ : Continuous d₀) {K : Set P} (hK : IsCompact K) :
    ((fun p => finS ψ g (d p) (s p) (d₀ p)) '' K).Finite := by sorry
