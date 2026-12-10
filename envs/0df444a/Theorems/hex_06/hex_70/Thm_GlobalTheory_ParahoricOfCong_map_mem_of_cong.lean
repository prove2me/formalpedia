-- Prove2me | Theorems.hex_06.hex_70.Thm_GlobalTheory_ParahoricOfCong_map_mem_of_cong
-- name    : GlobalTheory.ParahoricOfCong.map_mem_of_cong
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:42:37.006513+00:00
-- url     : https://prove2.me/theorems/06708964-b242-5661-b17c-ef4e705a44b8
-- title:
--   Parahoric Of Cong: map mem of cong
-- statement:
--   The Parahoric Of Cong construction uses the map mem of cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfCongOneModQ.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfCongOneModQ.lean#L19-L26

import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
import Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfCongOneModQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.ParahoricOfCong
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.ParahoricOfCong.map_mem_of_cong {N : ℕ} (q : E) (M : Submodule (𝓞 E) (Sp E N)) (hM : M ≤ stdAt E N P)
    (hqM : ∀ y : Sp E N, q⁻¹ • y ∈ stdAt E N P → y ∈ M)
    (h : Sp E N ≃ₗ[E] Sp E N) (hh : ∀ x ∈ stdAt E N P, q⁻¹ • (h x - x) ∈ stdAt E N P) :
    ∀ x ∈ M, h x ∈ M := by sorry
