-- Prove2me | solution 1 for RootFieldNumerics.GeoComb.monoLines_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:27.362032+00:00
-- url     : https://prove2.me/submissions/85185971-d199-4c86-9e0f-5060cfb6b97e

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_d0.hex_63.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelPointsIntegral
import Theorems.hex_35.hex_24.Thm_RootFieldNumerics_GeoComb_exists_perm_of_map_eq
import Theorems.hex_58.hex_63.Thm_RootFieldNumerics_GeoComb_toMultiset_word

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open RootFieldNumerics RootFieldNumerics.GeoComb
namespace RootFieldNumerics.GeoComb
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {J : Type} (ℓ : J → HermLine ι)
    {d : ℕ} (w : Fin d → J) :
    ∃ σ : Equiv.Perm (Fin d), ∀ k, monoLines ℓ (∑ k, Finsupp.single (w k) 1) d k = ℓ (w (σ k)) := by
  set m : J →₀ ℕ := ∑ k, Finsupp.single (w k) 1 with hm
  set L : List J := (Finsupp.toMultiset m).toList with hL
  have hML : (L : Multiset J) = Finset.univ.val.map w := by
    rw [hL, Multiset.coe_toList, hm, toMultiset_word]
  have hlen : L.length = d := by
    have := congrArg Multiset.card hML
    simpa using this
  let f : Fin d → J := fun k => L.get (Fin.cast hlen.symm k)
  have hf : List.ofFn f = L :=
    List.ext_get (by simp [hlen]) (fun i h1 h2 => by simp [f])
  have hmap : Finset.univ.val.map f = Finset.univ.val.map w := by
    rw [Fin.univ_val_map, hf, hML]
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq f w hmap
  refine ⟨σ, fun k => ?_⟩
  have hk : (k : ℕ) < L.length := by
    rw [hlen]
    exact k.2
  rw [← hσ k]
  simp only [monoLines]
  rw [dif_pos hk]
  rfl
end RootFieldNumerics.GeoComb
