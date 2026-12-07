-- Prove2me | Theorems.hex_14.hex_4d.Thm_GlobalTheory_UnipCoord_conj_nmat
-- name    : GlobalTheory.UnipCoord.conj_nmat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:11.057813+00:00
-- url     : https://prove2.me/theorems/144de536-b643-5f37-ab24-a21bccb7c1fb
-- title:
--   Unip Coord: conj nmat
-- statement:
--   The Unip Coord construction uses the conj nmat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergUnipotentCoordinates.lean#L80-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergUnipotentCoordinates.lean#L80-L99

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
import Definitions.hex_2d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentFundamentalDomainExists
import Definitions.hex_c2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergUnipotentCoordinates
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipCoord.conj_nmat {σ : E →ₐ[F] E} (hσ : ∀ a, σ (σ a) = a) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (m : UA σ J)
    (x u : Fin n → AE F E) (c t : AE F E) (hx : mat m *ᵥ x = cA σ t • x) (hu : mat m *ᵥ u = u) :
    mat m * nmat σ J x u c * mat m⁻¹ = nmat σ J x (t • u) (t * cA σ t * c) := by sorry
