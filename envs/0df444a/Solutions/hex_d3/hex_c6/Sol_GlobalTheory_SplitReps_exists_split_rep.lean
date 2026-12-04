-- Prove2me | solution 1 for GlobalTheory.SplitReps.exists_split_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:52:13.000462+00:00
-- url     : https://prove2.me/submissions/7ba3bbcd-0acf-4efe-b220-fa9335660c0f

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MovedOfSplitPl
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPrincipalLevelSubgroupOpen
import Definitions.hex_44.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitAt
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Theorems.hex_79.hex_0a.Thm_GlobalTheory_SplitReps_suppSplit_mono
import Theorems.hex_0f.hex_5c.Thm_GlobalTheory_SplitReps_finCong_mono
import Theorems.hex_77.hex_83.Thm_GlobalTheory_UnRep_Space_exists_rep_suppSplit
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_UnRep_exists_rep_suppSplit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitReps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.AdLat GlobalTheory.UnRep.FullReps
variable {D : D7}
namespace GlobalTheory.SplitReps
theorem _root_.solution (V : HSp D) {J' : Subgroup (Bridge.Gf V)} {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hK : ∀ k ∈ GfC V, GlobalTheory.Member.FinCong V N₀ k → FWT.fin V k ∈ J') {N : ℕ} (hN : 0 < N) (g : Bridge.Gf V) :
    ∃ h : GA D V, (h ∈ GfC V ∧ GlobalTheory.UnRep.SuppSplit (GlobalTheory.Member.cF D) N (finHom V h).1) ∧
      ∃ (γ : GQ V) (k : J'), g = Bridge.ratF V γ * FWT.fin V h * k := by
  obtain ⟨_, g, rfl⟩ := g
  obtain ⟨γ, hγ, a, ha, h, hh, k, hk, e, hc, hs⟩ :=
    GlobalTheory.UnRep.Space.exists_rep_suppSplit D V (N * N₀) (Nat.mul_pos hN hN₀) g
  refine ⟨h, ⟨hh, suppSplit_mono (dvd_mul_right _ _) hs⟩, ⟨γ, hγ⟩,
    ⟨FWT.fin V k, hK k hk (finCong_mono (dvd_mul_left _ _) hc)⟩, Subtype.ext ?_⟩
  change finHom V g = finHom V γ * finHom V h * finHom V k
  rw [e, map_mul, map_mul, map_mul, show finHom V a = 1 from ha, mul_one]
end GlobalTheory.SplitReps
