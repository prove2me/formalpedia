-- Prove2me | Theorems.hex_07.hex_95.Thm_GlobalTheory_Per_IsFJPos_isLinearMap
-- name    : GlobalTheory.Per.IsFJPos.isLinearMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:53:25.644497+00:00
-- url     : https://prove2.me/theorems/0795147a-b336-5842-b7fa-d64a44bca18e
-- title:
--   Is FJPos: is Linear Map
-- statement:
--   The Is FJPos construction uses the is Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L566-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/IsBesPosOfBesselTied.lean#L566-L589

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

theorem GlobalTheory.Per.IsFJPos.isLinearMap {L : HSp D} {k : X.FJd A B ι ≃ₗ[ℂ] X.Sch L A} {d : FJDat L A B ι} {p : X.Pos A B ι}
    (h : IsFJPos Wl k d p) {μ 𝓕 ν 𝓝} (hv : IsVolPair D A μ 𝓕) (hN : IsUnitN B d.eM ν 𝓝) {s : GA D A → GA D B}
    (hs : ∀ g, EmbRel B A ι (s g) g) {φ : X.AF A} (hφ : IsAniso A ∨ φ ∈ X.cusp A) (F : X.cusp B)
    (hc : ∀ Φ, d.Conv Wl.ψ (omZ Wl L A Φ) μ 𝓕 ν 𝓝 s (T.ev A φ) (T.ev B (F : X.AF B))) :
    IsLinearMap ℂ fun σ => X.Bper A B ι p σ φ F := by sorry
