-- Prove2me | solution 1 for GlobalTheory.TrueGeo.FinLow.exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:51:04.345477+00:00
-- url     : https://prove2.me/submissions/c6e72cc2-5a4a-4ed5-88d1-e1cf5770db4c

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundAffine
import Definitions.hex_d2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedSectionsFiniteMetricBound
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.FinLow
open SmallSec
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.TrueGeo.FinLow
theorem _root_.solution {O R : Type} [CommRing O] [IsDomain O] [CommRing R] (ρ : O →+* R) (I : Ideal R)
    (h : ∀ P : Ideal R, P.IsPrime → P.comap ρ = ⊥ → ¬ I ≤ P) : ∃ a : O, a ≠ 0 ∧ ρ a ∈ I := by
  by_contra hne
  obtain ⟨P, hP, hIP, hd⟩ := Ideal.exists_le_prime_disjoint I ((nonZeroDivisors O).map ρ)
    (Set.disjoint_left.2 fun _ hI ⟨a, ha, e⟩ => hne ⟨a, nonZeroDivisors.ne_zero ha, e ▸ hI⟩)
  refine h P hP (eq_bot_iff.2 fun a ha => ?_) hIP
  by_contra h0
  exact Set.disjoint_left.1 hd ha ⟨a, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩
end GlobalTheory.TrueGeo.FinLow
