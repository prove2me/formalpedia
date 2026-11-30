-- Prove2me | Theorems.hex_11.hex_66.Thm_GlobalTheory_OverCompare_IsRow_mem_stabFun_iff
-- name    : GlobalTheory.OverCompare.IsRow.mem_stabFun_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:00.720015+00:00
-- url     : https://prove2.me/theorems/1166cd5b-88de-5761-b10c-d4469074e3f3
-- title:
--   Is Row: mem stab Fun iff
-- statement:
--   The Is Row construction uses the mem stab Fun iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L477-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L477-L516

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.OverCompare.IsRow.mem_stabFun_iff {Λ : Submodule O (n → K)} {b : GL n K} (h : IsFrame Λ b)
    {f : Λ →ₗ[O] IsLocalRing.ResidueField O} {φ : n → O ⧸ IsLocalRing.maximalIdeal O}
    (hf : IsRow b f φ) (g : GL n K) :
    g ∈ stabFun Λ f ↔ b⁻¹ * g * b ∈ congPre (algebraMap O K) (IsLocalRing.maximalIdeal O)
      (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.stabRow φ) := by sorry
