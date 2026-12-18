-- Prove2me | Theorems.hex_28.hex_73.Thm_GlobalTheory_T_triple_exists_invariant_pairing
-- name    : GlobalTheory.T.triple_exists_invariant_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T05:01:51.089691+00:00
-- url     : https://prove2.me/theorems/2873d77a-073f-5e1a-9e3e-8a66b87f04b7
-- title:
--   T: triple exists invariant pairing
-- statement:
--   The T construction uses the triple exists invariant pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleExistsInvariantPairingStatement.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleExistsInvariantPairingStatement.lean#L16-L24

import Mathlib
import Definitions.hex_41.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistsInvariantPairing
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_6a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleArchimedeanComponents
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_16.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSubgroupUnitaryPointsSupportedAtPlaStatement
import Definitions.hex_cf.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleExistsInvariantPairingStatement
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.triple_exists_invariant_pairing : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∃ Bf : GlobalTheory.ThK.Fn F a (a + a') → GlobalTheory.ThK.Fn F a (a + a') → ℂ,
    (∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, ∀ Θ ∈ GlobalTheory.ThK.PolData B G.M, Bf (Φ + Ψ) Θ = Bf Φ Θ + Bf Ψ Θ) ∧
    (∀ c : ℂ, ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, Bf (c • Φ) Ψ = c * Bf Φ Ψ) ∧
    (∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, Bf Ψ Φ = starRingEnd ℂ (Bf Φ Ψ)) ∧
    (∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, 0 ≤ (Bf Φ Φ).re) ∧
    (∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, ∀ h ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v), ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, ∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M,
      Bf (om (1, h) Φ) (om (1, h) Ψ) = Bf Φ Ψ) ∧
    (∀ Φ ∈ GlobalTheory.ThK.PolData B G.M, Bf Φ Φ = 0 ↔ G.M.I om Φ = 0) := by sorry
