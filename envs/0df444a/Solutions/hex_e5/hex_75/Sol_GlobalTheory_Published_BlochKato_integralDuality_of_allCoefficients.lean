-- Prove2me | solution 1 for GlobalTheory.Published.BlochKato.integralDuality_of_allCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:55:50.222434+00:00
-- url     : https://prove2.me/submissions/5d3dde85-8ed0-45a8-80e0-10c93b1e4297

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Theorems.hex_de.hex_de.Thm_GlobalTheory_Published_BlochKato_goodO_padicInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Module
open GlobalTheory.Published.BlochKato
variable {l : ℕ} [Fact l.Prime]
variable {G : Type} [Group G] [TopologicalSpace G] {K₀ K : Type} [Field K₀] [Field K]
    [Algebra ℚ_[l] K₀] [Algebra ℚ_[l] K] [Algebra K₀ K] [IsScalarTower ℚ_[l] K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra ℚ_[l] B] [Algebra K₀ B] [IsScalarTower ℚ_[l] K₀ B]
    [Algebra ℚ_[l] BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower ℚ_[l] K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower ℚ_[l] K₀ BdR]
    {PD : PeriodData G ℚ_[l] K₀ K B BdR}
namespace GlobalTheory.Published.BlochKato
theorem _root_.solution (h : bkBCore PD) : IntegralDuality PD := by
  intro L1 hL1 V _ _ _ _ _ _ _ _ _ V' _ _ _ _ _ _ _ _ _ ρ ρ' L L' P hc hc' hdR hP
  exact h ℚ_[l] ℤ_[l] goodO_padicInt L1 hL1 { V := V, ρ := ρ, cont := hc } { V := V', ρ := ρ', cont := hc' }
    L L' P hdR hP
end GlobalTheory.Published.BlochKato
