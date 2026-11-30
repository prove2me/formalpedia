-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.RL.inPN_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:01:14.42023+00:00
-- url     : https://prove2.me/submissions/7e7c8329-8637-4604-a661-330b2f44c2ec

import Mathlib
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_3e.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_Pi0PowSmulInjective
import Theorems.hex_d5.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_RL_map_smulA
import Theorems.hex_b2.hex_e6.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_map_smulA
import Theorems.hex_a9.hex_ed.Thm_Formalism_MainNotions_WachCoordinates_Br_map_smulA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.RL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
variable (hc₁ : IsCrys PD T₁.ρ) (hc₂ : IsCrys PD T₂.ρ)
include hc₁ hc₂
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.RL
theorem _root_.solution {k : ℕ} {x : W.DD T₁} (h : Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₁ k x) :
    Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ k (W.map F x) := by
  obtain ⟨y, hy, hΔ, rfl⟩ := h
  exact ⟨W.map F y, W.map_N F hc₁ hc₂ y hy, fun δ hδ => by rw [← W.map_γ, hΔ δ hδ],
    map_smulA W F _ y⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound.RL
