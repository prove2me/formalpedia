-- Prove2me | Theorems.hex_34.hex_e6.Thm_GlobalTheory_Mem_Col2_ChEx_smul_sub_mem_of_princ
-- name    : GlobalTheory.Mem.Col2.ChEx.smul_sub_mem_of_princ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-11T06:46:59.317598+00:00
-- url     : https://prove2.me/theorems/34e6923d-4dd5-5545-b02f-8887d1169595
-- title:
--   Ch Ex: smul sub mem of princ
-- statement:
--   The Ch Ex construction uses the smul sub mem of princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenLevelCutByCosetStabiliser.lean#L44-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OpenLevelCutByCosetStabiliser.lean#L44-L70

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_99.hex_fd.Def_Formalism_LocalToGlobal_Columns_QthPrincInv
import Definitions.hex_ad.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenLevelCutByCosetStabiliser
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChEx
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n : ℕ}

theorem GlobalTheory.Mem.Col2.ChEx.smul_sub_mem_of_princ {P : HeightOneSpectrum (𝓞 E)} {N a : ℕ} (g : ↥(GLint E n P))
    (hg : lqPrinc P (N + a) (g : Sp E n ≃ₗ[E] Sp E n)) {c : E} {z : Sp E n}
    (ha : ∀ j, P.valuation E (c⁻¹ * z j) ≤ WithZero.exp (a : ℤ)) {x : Sp E n}
    (hx : c⁻¹ • (x - z) ∈ stdAt E n P) : c⁻¹ • ((g : Sp E n ≃ₗ[E] Sp E n) x - z) ∈ stdAt E n P := by sorry
