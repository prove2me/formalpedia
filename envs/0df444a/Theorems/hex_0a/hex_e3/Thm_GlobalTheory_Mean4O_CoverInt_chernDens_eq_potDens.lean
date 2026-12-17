-- Prove2me | Theorems.hex_0a.hex_e3.Thm_GlobalTheory_Mean4O_CoverInt_chernDens_eq_potDens
-- name    : GlobalTheory.Mean4O.CoverInt.chernDens_eq_potDens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:25:33.516982+00:00
-- url     : https://prove2.me/theorems/0ae3a962-18e6-5734-a172-d6f10e6d8cb6
-- title:
--   Cover Int: chern Dens eq pot Dens
-- statement:
--   The Cover Int construction uses the chern Dens eq pot Dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianRelationChartCompat.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianRelationChartCompat.lean#L12-L31

import Mathlib
import Definitions.hex_bd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTChartSource
import Definitions.hex_a6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationChartCompat
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory GlobalTheory.ChartGlue GlobalTheory.Mean4O.CoverInt
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CoverInt
set_option autoImplicit false

theorem GlobalTheory.Mean4O.CoverInt.chernDens_eq_potDens : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (e : ℕ) (M : Man e) (I : ManIs M Y) (ε : (𝓞 F →+* ℂ) → Fin (M.n + 1)) (π : ∀ σ, CxPts V.p σ → M.X (ε σ)) (L : HermLB V.p) (P : M.Pot), HessRel ε π L P → ∀ σ, Continuous (π σ) → ∀ (c : AlgChart Y.str (I.ε (ε σ)) e) (c' : AlgChart V.p σ e), (∀ w ∈ c'.e.source, I.pt _ (π σ w) ∈ c.e.source → c'.e w = c.e (I.pt _ (π σ w))) → ∀ w ∈ c'.e.source, I.pt _ (π σ w) ∈ c.e.source → c'.chernDens (L.φ σ) w = potDens I (P (ε σ)) c (π σ w) := by sorry
