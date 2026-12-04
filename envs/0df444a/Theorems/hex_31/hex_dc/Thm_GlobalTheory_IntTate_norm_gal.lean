-- Prove2me | Theorems.hex_31.hex_dc.Thm_GlobalTheory_IntTate_norm_gal
-- name    : GlobalTheory.IntTate.norm_gal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:25:39.768813+00:00
-- url     : https://prove2.me/theorems/31dcd9c8-41a5-5af6-adce-c4deb6f2f954
-- title:
--   Int Tate: norm gal
-- statement:
--   The Int Tate construction uses the norm gal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTateInertiaCyclotomicTwistTorsion.lean#L233-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralTateInertiaCyclotomicTwistTorsion.lean#L233-L234

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_3c.hex_75.Thm_GaloisNormAlt_Bridge_RingBasics_norm_gal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.IntTate.norm_gal (σ : PadicAlgCl l ≃ₐ[W] PadicAlgCl l) (x : PadicAlgCl l) : ‖σ x‖ = ‖x‖ := by sorry
