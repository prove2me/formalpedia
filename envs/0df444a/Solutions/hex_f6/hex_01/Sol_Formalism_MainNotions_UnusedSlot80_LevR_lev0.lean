-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.lev0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:23.549912+00:00
-- url     : https://prove2.me/submissions/4bc927de-94bc-427a-ac02-65c7a306c1fd

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Theorems.hex_ae.hex_d9.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_zero
import Theorems.hex_df.hex_2d.Thm_Formalism_MainNotions_UnusedSlot80_LevR_levN_letE
import Theorems.hex_79.hex_3c.Thm_Formalism_MainNotions_UnusedSlot80_LevR_dR_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (ζ : LL) (τ : K →ₐ[Qp] LL)
    (hτ : Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ≤ DdRE PD T.ρ τ)
    (h4 : (∀ (x : ↥(W.N T)) (k : ℤ), W.levN T c ζ ((letE c : LetA O n) • x) k ∈
        Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c ⊓ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-k)) ∧
      ∀ (k : ℤ), ∀ w ∈ FildR PD T.ρ τ (-k), ∃ (x : ↥(W.N T)) (a : LL), a ≠ 0 ∧
        (∀ j < k, a • W.levN T c ζ ((letE c : LetA O n) • x) j ∈
          Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-j + 1)) ∧
        a • W.levN T c ζ ((letE c : LetA O n) • x) k - w ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ (-k + 1)) :
    Lv1 W T c 0 ζ ∧ Lv2 W T c 0 ζ := by
  have sep : ∀ (a : ℤ) z, z ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c → z ∈ Formalism.MainNotions.DeltaInvariantLattices.FilC (PD := PD) T τ a →
      z ∈ Formalism.MainNotions.WachCoordinates.FilLev W T c 0 a := by
    intro a z hz hC
    rw [filLev_zero]
    exact Submodule.mem_inf.mpr ⟨hz, dR_sep T.ρ τ a (Submodule.mem_inf.mpr ⟨hτ hz, hC⟩)⟩
  refine ⟨fun x k => ?_, fun k w hw => ?_⟩
  · rw [← levN_letE]
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp (h4.1 x k)
    exact sep _ _ h1 h2
  · rw [filLev_zero] at hw
    obtain ⟨hwD, hwF⟩ := Submodule.mem_inf.mp hw
    obtain ⟨x, a, ha, hj, hk⟩ := h4.2 k w (Submodule.mem_inf.mpr ⟨hτ hwD, hwF⟩)
    have hD : ∀ j, W.levN T c ζ ((letE c : LetA O n) • x) j ∈ Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c :=
      fun j => (Submodule.mem_inf.mp (h4.1 x j)).1
    exact ⟨(letE c : LetA O n) • x, a, ha,
      fun j hj' => sep _ _ ((Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c).smul_mem a (hD j)) (hj j hj'),
      sep _ _ ((Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c).sub_mem ((Formalism.MainNotions.DeltaInvariantLattices.ιDi W T c).smul_mem a (hD k)) hwD) hk⟩
end Formalism.MainNotions.UnusedSlot80.LevR
