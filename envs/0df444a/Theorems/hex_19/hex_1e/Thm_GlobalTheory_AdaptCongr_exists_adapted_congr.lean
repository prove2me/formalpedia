-- Prove2me | Theorems.hex_19.hex_1e.Thm_GlobalTheory_AdaptCongr_exists_adapted_congr
-- name    : GlobalTheory.AdaptCongr.exists_adapted_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:18:00.11414+00:00
-- url     : https://prove2.me/theorems/191e67a6-7fa9-5a0b-a93c-738204f6d738
-- title:
--   Adapt Congr: exists adapted congr
-- statement:
--   The Adapt Congr construction uses the exists adapted congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedCongr.lean#L104-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedCongr.lean#L104-L157

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdaptCongr
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.Move

theorem GlobalTheory.AdaptCongr.exists_adapted_congr : ∀ (D : D7) (T : Full D) (_hF : LawsFull T) (j : ℕ) (_hj : InR D j) (n : ℕ) (Λ : GenLat D.host.E n) (e : ℕ), 0 < badN D → Λ.Unimod → Λ.TrivAt (badN D) → Λ.TrivAt (T.dδ j n).l₂.M → ∀ la : HeightOneSpectrum (𝓞 T.Q.c.F), (∀ p ∈ (D.host.small ∪ {D.host.q, D.host.d, D.host.g 0, D.host.g 1, (T.dδ j n).pd} : Finset ℕ), ((p : 𝓞 T.Q.c.F) ∉ la.asIdeal)) → ∃ Λ' : GenLat D.host.E n, (∃ ga : (Fin n → D.host.E) ≃ₗ[D.host.E] (Fin n → D.host.E), (∀ v w : Fin n → D.host.E, ∑ i, IsCMField.complexConj D.host.E (ga v i) * ga w i = ∑ i, IsCMField.complexConj D.host.E (v i) * w i) ∧ Λ'.La = Λ.La.map ((ga : (Fin n → D.host.E) →ₗ[D.host.E] (Fin n → D.host.E)).restrictScalars (𝓞 D.host.E)) ∧ ∃ t : ℕ, Nat.Coprime t ((badN D * (T.dδ j n).l₂.M) ^ (e + 1)) ∧ ∀ v ∈ stdLat D.host.E n, ∃ u ∈ stdLat D.host.E n, t • (ga v - v) = ((badN D * (T.dδ j n).l₂.M) ^ (e + 1)) • u) ∧ Λ'.Unimod ∧ Λ'.TrivAt (badN D) ∧ Λ'.TrivAt (T.dδ j n).l₂.M ∧ Λ'.TrivAt (Ideal.absNorm la.asIdeal) ∧ (∃ k : ℕ, (k : 𝓞 T.Q.c.F) ∉ la.asIdeal ∧ Ideal.span {(k : 𝓞 D.host.E)} • Λ'.La ≤ stdLat D.host.E n ∧ Ideal.span {(k : 𝓞 D.host.E)} • stdLat D.host.E n ≤ Λ'.La) ∧ (∃ m : 𝓞 D.host.E, m ≠ 0 ∧ Ideal.span {m} • Λ'.La ≤ stdLat D.host.E n ∧ Ideal.span {m} • stdLat D.host.E n ≤ Λ'.La ∧ ∀ P : Ideal (𝓞 D.host.E), P.IsPrime → m ∈ P → P.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ≠ P ∧ ((badN D * (T.dδ j n).l₂.M * Ideal.absNorm la.asIdeal : ℕ) : 𝓞 D.host.E) ∉ P) ∧ GenLat.SplitSupp T.Q.H Λ' ∧ ∃ N' : ℕ, Λ'.LevOK N' (T.dδ j n).l₂.M ∧ ((N' : 𝓞 T.Q.c.F) ∉ la.asIdeal) := by sorry
