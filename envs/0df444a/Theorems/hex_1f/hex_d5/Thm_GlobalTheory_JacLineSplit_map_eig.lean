-- Prove2me | Theorems.hex_1f.hex_d5.Thm_GlobalTheory_JacLineSplit_map_eig
-- name    : GlobalTheory.JacLineSplit.map_eig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:17:42.656026+00:00
-- url     : https://prove2.me/theorems/1fd56dc9-f1f2-564b-a497-840e212a6fa5
-- title:
--   Jac Line Split: map eig
-- statement:
--   The Jac Line Split construction uses the map eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalVectorSplit.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalVectorSplit.lean#L48-L53

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
import Definitions.hex_d0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterSmoothUnitary
import Definitions.hex_46.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLineKernelDecomposition
import Definitions.hex_59.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
import Definitions.hex_b6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedLocalPlaceExtensionStatement
import Definitions.hex_74.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalVectorSplit
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory GlobalTheory.JacLineSplit
variable {Φ I G : Type} [AddCommGroup Φ] [Module ℂ Φ] [AddCommGroup I] [Module ℂ I] [Group G]

theorem GlobalTheory.JacLineSplit.map_eig (π : Representation ℂ G I) (P : Φ →ₗ[ℂ] I) (q s : G) (C : ℂ) {φa φ₁ : Φ} {fa : I}
    (hPa : P φa = π q fa) (h1 : P φ₁ = π (q * s * q⁻¹) (P φa)) : P (φ₁ - C • φa) = π q (π s fa - C • fa) := by sorry
