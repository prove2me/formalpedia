-- Prove2me | solution 1 for GlobalTheory.PlaceRestrict.places_restrict_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:18:18.120251+00:00
-- url     : https://prove2.me/submissions/c125be57-0192-4431-a2a3-1ed1c05f2e53

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_6f.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HPlaces
import Definitions.hex_60.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_WeakApprox
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
import Theorems.hex_2e.hex_b2.Thm_GlobalTheory_PlaceRestrict_exists_orders
import Theorems.hex_a2.hex_59.Thm_GlobalTheory_PlaceRestrict_exists_integral_lift
import Theorems.hex_ba.hex_4b.Thm_GlobalTheory_PlaceRestrict_wres_injOn
import Theorems.hex_23.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_admissible_over_prime
import Theorems.hex_2b.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_places_over_la


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0 IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaceRestrict
open ReciprocityTheory.ChartRestriction.G.T0.ValuationResidueLemmas
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {Ω : ι → Type} [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)]
  {WT : Type} [AddCommGroup WT]
  {A : ι → Type} [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
  [∀ c, Algebra (𝓞 K) (A c)]
  {𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)}
namespace GlobalTheory.PlaceRestrict
theorem _root_.solution (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι]
    (Ω : ι → Type) [∀ c, Field (Ω c)] [∀ c, Algebra K (Ω c)] (WT : Type) [AddCommGroup WT]
    (A : ι → Type) [∀ c, CommRing (A c)] [∀ c, Algebra (Ω c) (A c)] [∀ c, Algebra K (A c)]
    [∀ c, Algebra (𝓞 K) (A c)] (𝒜 : (c : ι) → WT → Submodule (Ω c) (A c)) (d : Data K ι Ω WT A)
    (hd : d.AxH 𝒜) (h : d.S1) (la : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : ι) :
    (d.PlOver la c).Finite ∧ Set.InjOn (d.Wres c) (d.PlOver la c) ∧
      (∀ n : AddValuation (OmS (Ω c) d.D d.N) (WithTop ℤ) → ℤ,
        ∃ g : Ω c, g ≠ 0 ∧ ∀ w ∈ d.PlOver la c, d.Wres c w g = n w) ∧
      (∀ G : WT, ∃ e ∈ 𝒜 c G, e ≠ 0 ∧ ∀ w ∈ d.PlOver la c, d.ord c (d.Wres c w) G e = 0) ∧
      ∀ w ∈ d.PlOver la c, ∀ a : Ω c, 0 ≤ d.Wres c w a →
        ∃ l : Ω c, (∀ w' ∈ d.PlOver la c, 0 ≤ d.Wres c w' l) ∧ 0 < d.Wres c w (a - l) := by
  have hfin := (d.places_over_la hd h la c).1
  have hinj := wres_injOn d hd h la c
  have hadm : ∀ w ∈ d.PlOver la c, d.admitted c (d.Wres c w) := fun w hw => (d.admissible_over_prime hd h la c w hw).1
  have hn : ∀ w ∈ d.PlOver la c, IsNormDiscrete (d.Wres c w) := fun w hw => (hadm w hw).1
  refine ⟨hfin, hinj, exists_orders _ hfin _ hinj hn, fun G => ?_,
    exists_integral_lift _ hfin _ hinj hn⟩
  haveI : Nontrivial (𝒜 c G) := Module.nontrivial_of_finrank_pos (R := Ω c)
    (by rw [hd.finrank_one c G]; exact zero_lt_one)
  obtain ⟨e0, he0⟩ := exists_ne (0 : 𝒜 c G)
  have he0' : (e0 : A c) ≠ 0 := fun h0 => he0 (Subtype.ext h0)
  obtain ⟨g, hg0, hg⟩ := exists_orders _ hfin _ hinj hn
    (fun w => -d.ord c (d.Wres c w) G (e0 : A c))
  refine ⟨g • (e0 : A c), (𝒜 c G).smul_mem g e0.2, smul_ne_zero hg0 he0', fun w hw => ?_⟩
  have := hd.ord_smul c _ (hadm w hw) g e0.2 he0' hg0
  rw [hg w hw, ← WithTop.coe_add, neg_add_cancel] at this
  exact_mod_cast this
end GlobalTheory.PlaceRestrict
