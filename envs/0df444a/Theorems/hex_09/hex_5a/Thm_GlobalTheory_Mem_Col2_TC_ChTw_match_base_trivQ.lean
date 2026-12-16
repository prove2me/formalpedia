-- Prove2me | Theorems.hex_09.hex_5a.Thm_GlobalTheory_Mem_Col2_TC_ChTw_match_base_trivQ
-- name    : GlobalTheory.Mem.Col2.TC.ChTw.match_base_trivQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:53:35.971026+00:00
-- url     : https://prove2.me/theorems/095a87d0-64e7-59c9-b460-9671f7f68deb
-- title:
--   Ch Tw: match base triv Q
-- statement:
--   The Ch Tw construction uses the match base triv Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartsTupleTrivQ.lean#L23-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartsTupleTrivQ.lean#L23-L40

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChart
import Definitions.hex_e8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsOfLocMv
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_db.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelLocalGroupEqOfAgreeOffPlaces
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelTwistTrivialLocalMove
import Definitions.hex_9a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatchTupleChartMemberChart
import Definitions.hex_4e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointChartMulTwist
import Definitions.hex_fd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotTwistPlaceReferenceTuple
import Definitions.hex_19.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimes
import Definitions.hex_b5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartsTupleTrivQ
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw
set_option maxHeartbeats 8000000

theorem GlobalTheory.Mem.Col2.TC.ChTw.match_base_trivQ : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (u : B.Word) (a : I.ι) (Q : Finset (HeightOneSpectrum (𝓞 B.host.F))) (i : ℕ), i ≤ B.R.m → ∀ (Ch0 : Type) (chOf0 : (I.stp u I.mu0 i).Cl → Ch0) (Lb0 : Ch0 → Submodule (𝓞 B.host.E) (Fin (B.R.N i) → B.host.E)) (U0 : Ch0 → Subgroup (GA B (B.R.N i))) (chi0 : ∀ β, U0 β →* ℂˣ) (y0 : (I.stp u I.mu0 i).Cl → GA B (B.R.N i)) (st0 : ∀ c, (I.stp u I.mu0 i).Stab c → GL (Fin (B.R.N i)) B.host.E) (k0 : Ch0 → GA B (B.R.N i)), 1 ≤ i → i < B.R.m → (∀ v, v ∈ Q ↔ I.UnderQ a v) → I.Reads u I.mu0 i chOf0 Lb0 U0 chi0 y0 st0 k0 → ∃ (g : Chart I u a i → Ch0) (k : Chart I u a i → GA B (B.R.N i)), AdmK I u a i k ∧ (∀ β (v : HeightOneSpectrum (𝓞 B.host.F)), I.UnderQ a v → bc (prV (E := B.host.E) v) (k β) = 1) ∧ ∀ β, ∃ c, chartOf I u a i c = β ∧ ∃ c0, chOf0 c0 = g β ∧ ∀ x : GA B (B.R.N i), (∀ v ∈ Q, bc (prV (E := B.host.E) v) x = 1) → (∀ κ, LocMv I u a i c ((k β)⁻¹ * x * k β) κ → ∃ κ0, LocMv I u I.mu0 i c0 ((k0 (g β))⁻¹ * x * k0 (g β)) κ0 ∧ (I.stp u a i).chr c.1 κ = (I.stp u I.mu0 i).chr c0.1 κ0) ∧ (∀ κ0, LocMv I u I.mu0 i c0 ((k0 (g β))⁻¹ * x * k0 (g β)) κ0 → ∃ κ, LocMv I u a i c ((k β)⁻¹ * x * k β) κ) := by sorry
