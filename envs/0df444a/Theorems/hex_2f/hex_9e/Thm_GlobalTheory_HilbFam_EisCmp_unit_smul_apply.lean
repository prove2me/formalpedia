-- Prove2me | Theorems.hex_2f.hex_9e.Thm_GlobalTheory_HilbFam_EisCmp_unit_smul_apply
-- name    : GlobalTheory.HilbFam.EisCmp.unit_smul_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:04:18.088068+00:00
-- url     : https://prove2.me/theorems/2f9e3f7c-8c6e-5a78-864d-5f699a8e1bea
-- title:
--   Eis Cmp: unit smul apply
-- statement:
--   The Eis Cmp construction uses the unit smul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertEisensteinLatticeValueOfEisensteinSerie.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHilbertEisensteinLatticeValueOfEisensteinSerie.lean#L39-L40

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_4a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertEisensteinLatticeValueOfEisensteinSerie
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OmegaFactorization_eisClass_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (LatPair latRel eisClass eisTerm latPt eisClass_mk)
open GlobalTheory GlobalTheory.HilbFam GlobalTheory.HilbFam.EisCmp
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbFam.EisCmp.unit_smul_apply (ε : (𝓞 F)ˣ) (v : Fin 2 → F) (i : Fin 2) : (ε • v) i = ((ε : 𝓞 F) : F) * v i := by sorry
