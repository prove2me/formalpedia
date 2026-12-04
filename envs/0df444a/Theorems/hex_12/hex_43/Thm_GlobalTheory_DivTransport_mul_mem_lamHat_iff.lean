-- Prove2me | Theorems.hex_12.hex_43.Thm_GlobalTheory_DivTransport_mul_mem_lamHat_iff
-- name    : GlobalTheory.DivTransport.mul_mem_lamHat_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:42:41.040748+00:00
-- url     : https://prove2.me/theorems/12432eee-c0c3-5222-8ff6-34a9c435146e
-- title:
--   Div Transport: mul mem lam Hat iff
-- statement:
--   The Div Transport construction uses the mul mem lam Hat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivGOfLocalIsometry.lean#L54-L61

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivGOfLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DivTransport
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.DivTransport.mul_mem_lamHat_iff [NumberField E] [StarRing E] (V : HSpace E) {v : HeightOneSpectrum (𝓞 F)}
    {ε : Af F ⊗[F] E} (hε : ∀ w, w ≠ v → evF E w ε = 0) (x : Fin V.rank → Af F ⊗[F] E) :
    (fun a => ε * x a) ∈ lamHat F V ↔ evF E v ε • evVec v x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V v := by sorry
