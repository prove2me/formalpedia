-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.frobenius_sq_bound_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:38.107753+00:00
-- url     : https://prove2.me/submissions/97733cfb-7281-400b-bcb5-5621081cdc62

import Definitions.hex_ec.hex_b7.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqComparisonLetter
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_6a.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LemmaDN0
import Definitions.hex_9b.hex_26.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusSqBoundOfLocal
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_a2.hex_7b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmpD_osmul
import Theorems.hex_a6.hex_d9.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmp_of_mem_X
import Theorems.hex_b8.hex_e7.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_cmp_up
import Theorems.hex_56.hex_01.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_exists_inI_inPN_pow_smul_sub_map
import Theorems.hex_95.hex_71.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_sq_comparison_letter
import Theorems.hex_f4.hex_fd.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_frobenius_sq_mem_lattice_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries TensorProduct Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDomain O] (hs : W.s = 1) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)
    (h3₁ : Formalism.MainNotions.DeltaInvariantLattices.p3 W T₁) (h3₂ : Formalism.MainNotions.DeltaInvariantLattices.p3 W T₂)
    (hmod₁ : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₁ W.π₀) (hmod₂ : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T₂ W.π₀)
    {c : ZMod n} {kB hh bb η' b' S : ℕ}
    (hM₁ : ∀ z ∈ W.Nl T₁ (c - 1), W.Q ^ kB • W.φD T₁ z ∈ W.N T₁)
    (hM₂ : ∀ z ∈ W.Nl T₂ (c - 1), W.Q ^ kB • W.φD T₂ z ∈ W.N T₂)
    (hU : ∀ y ∈ W.Nl T₂ (c - 1), W.Q ^ bb • y ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W T₂ (W.Nl T₂ (c - 1 - 1)))
    (hMη : ∀ z ∈ W.Nl T₂ (c - 1 - 1), W.Q ^ η' • W.φD T₂ z ∈ W.N T₂)
    (hM₂' : ∀ z ∈ W.Nl T₂ (c - 1 - 1 - 1), W.Q ^ hh • W.φD T₂ z ∈ W.N T₂)
    (hD0c : ∀ x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ c, ((PD.p : O) ^ S) • x ∈ Xd W T₂ c kB)
    (hD0c2 : ∀ x ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ (c - 1 - 1),
      ((PD.p : O) ^ S) • x ∈ Xd W T₂ (c - 1 - 1) hh)
    (hle : DcrisL PD T₂.ρ (W.emb (c - 1)) ≤ FilCris PD T₂.ρ (b' : ℤ)) {k : ℤ}
    (hGc : ∀ x ∈ (fun z => φVB PD (LL := LL) (V := T₂.V) (φVB PD (LL := LL) (V := T₂.V) z)) ''
        Formalism.MainNotions.CrystallineLiftingInputs.Dlat W T₂ (c - 1 - 1 - 1),
      x ∈ FilCris PD T₂.ρ (b' : ℤ) → (PD.p : LL) ^ k • x ∈ Formalism.MainNotions.CrystallineLiftingInputs.DlatImg W F (c - 1))
    {e pad : ℕ} (hexp : (e : ℤ) + hh = pad + k + bb)
    {y : W.DD T₂} (hy : y ∈ Formalism.MainNotions.RamifiedCoefficientChains.S9.NDl W T₂ c) :
    ∃ x : W.DD T₁, Formalism.MainNotions.CrystallineLiftingInputs.InI W T₁ c x ∧
      Formalism.MainNotions.CrystallineLiftingInputs.InPN W T₂ 1 (((PD.p : O) ^ (e + S + S)) • y - W.map F x) := by
  obtain ⟨y1, hy1, e1⟩ := cmp_of_mem_X W T₂ hs hR h3₂ hM₂ (hD0c y hy)
  obtain ⟨y2, hy2, e2⟩ := cmp_up W T₂ hs h3₂ hmod₂ hU hMη hy1
  obtain ⟨y3, hy3, e3⟩ := cmp_of_mem_X W T₂ hs hR h3₂ hM₂' (hD0c2 y2 hy2)
  have hG := hGc _ (frobenius_sq_mem_lattice_image W T₂ c hy3) (hle (frobenius_sq_comparison_letter W T₂ c hy3))
  refine exists_inI_inPN_pow_smul_sub_map W hs hR F h3₁ h3₂ hmod₁ hmod₂ hM₁ hM₂ hy
    (d1 := Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ y1) (d2 := Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ y2)
    (d3 := Formalism.MainNotions.ArcLiftingSetup.cmpD W T₂ y3) (s₁ := S) (s₂ := S) ?_ e2 ?_ hG hexp
  · rw [← e1, cmpD_osmul W T₂ _ (NDl_N W T₂ hy), map_pow, map_natCast]
  · rw [← e3, cmpD_osmul W T₂ _ (NDl_N W T₂ hy2), map_pow, map_natCast]
end Formalism.MainNotions.N.Pv.LocalLengthBound
