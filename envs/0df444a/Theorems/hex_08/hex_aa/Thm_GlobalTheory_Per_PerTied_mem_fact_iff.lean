-- Prove2me | Theorems.hex_08.hex_aa.Thm_GlobalTheory_Per_PerTied_mem_fact_iff
-- name    : GlobalTheory.Per.PerTied.mem_fact_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:52:42.997021+00:00
-- url     : https://prove2.me/theorems/08aa1a12-692a-52bd-8a34-2a5e0de2ea4a
-- title:
--   Per Tied: mem fact iff
-- statement:
--   The Per Tied construction uses the mem fact iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L548-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L548-L552

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}

theorem GlobalTheory.Per.PerTied.mem_fact_iff (P : PerTied Wl) (hr : A.rank < B.rank) :
    (∀ Φ, Φ ∈ X.fact A B ↔ IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsPure Wl.ψ (Wl.evS A B Φ ∘ kap A B) ∧ IsVacAE Wl.ψ A B (Wl.evS A B Φ)) ∧
    ∀ Φ, Φ ∈ X.fact B A ↔ IndefiniteRowSideFullHecke.SplittingKernelQuotients.IsPure Wl.ψ (Wl.evS B A Φ ∘ kapT A B) ∧ IsVacAE Wl.ψ B A (Wl.evS B A Φ) := by sorry
