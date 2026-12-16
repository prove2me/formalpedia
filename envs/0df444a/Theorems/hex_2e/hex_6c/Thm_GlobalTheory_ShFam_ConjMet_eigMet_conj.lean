-- Prove2me | Theorems.hex_2e.hex_6c.Thm_GlobalTheory_ShFam_ConjMet_eigMet_conj
-- name    : GlobalTheory.ShFam.ConjMet.eigMet_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:27:32.200379+00:00
-- url     : https://prove2.me/theorems/2e6c25e0-3013-54b2-bf69-94df2cb32aa6
-- title:
--   Conj Met: eig Met conj
-- statement:
--   The Conj Met construction uses the eig Met conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricConjugationSymmetry.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MetricConjugationSymmetry.lean#L149-L151

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ConjMet
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.ShFam.FlagCpt
open scoped ComplexOrder
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (x : ToroidalCompactificationData s)
  {σ σ' : κ.c.F →+* ℂ} {y : CxPts (genStr s.T.Z) σ} {y' : CxPts (genStr s.T.Z) σ'}
  {g : EigFrame s.T.Z σ (y.1 ≫ genι s.T.Z)} {g' : EigFrame s.T.Z σ' (y'.1 ≫ genι s.T.Z)}

theorem GlobalTheory.ShFam.ConjMet.eigMet_conj (e : y'.1 = spMap (starRingEnd ℂ) ≫ y.1) (hg : g.IsMap (starRingEnd ℂ) g')
    (τ : D.host.E →+* ℂ) : (x.eigMet σ').gram y' g' τ = ((x.eigMet σ).gram y g τ).map (starRingEnd ℂ) := by sorry
