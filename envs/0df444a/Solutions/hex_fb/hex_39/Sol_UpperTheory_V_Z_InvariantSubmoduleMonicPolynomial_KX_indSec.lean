-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX.indSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:38:04.058819+00:00
-- url     : https://prove2.me/submissions/5f0bc689-38e8-436b-b2f2-89f54dcb222d

import Mathlib
import Definitions.hex_1c.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_HeightTwoBlocks_ZeroLine
import Theorems.hex_67.hex_c6.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_KX_cont_cpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
theorem _root_.solution {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (S Kc : Subgroup G) (hS : IsClosed (S : Set G)) (hK : IsCompact (Kc : Set G)) (hs : ∀ g, ∃ p ∈ S, ∃ k ∈ Kc, g = p * k)
    (π : S →* M) (hπ : Continuous π) (F : M → ℂ) (hF : Continuous F) (ψ : G → ℂ) (hψ : Continuous ψ)
    (lam : Measure (S ⊓ Kc : Subgroup G)) [IsFiniteMeasure lam] [lam.IsMulLeftInvariant] :
    ∃ f : G → ℂ, Continuous f ∧ ∀ (p : S), ∀ k ∈ Kc,
      f (p * k) = ∫ u : (S ⊓ Kc : Subgroup G), F (π p * π ⟨u, u.2.1⟩) * ψ ((u : G)⁻¹ * k) ∂lam := by
  haveI : CompactSpace Kc := isCompact_iff_compactSpace.1 hK
  haveI : CompactSpace (S ⊓ Kc : Subgroup G) := isCompact_iff_compactSpace.1 (hK.inter_left hS)
  haveI : LocallyCompactSpace S := hS.locallyCompactSpace
  haveI : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology (S ⊓ Kc : Subgroup G) := TopologicalSpace.Subtype.secondCountableTopology _
  choose p hp k hk he using hs
  set Φ : S × G → ℂ := fun q => ∫ u : (S ⊓ Kc : Subgroup G), F (π q.1 * π ⟨u, u.2.1⟩) * ψ ((u : G)⁻¹ * q.2) ∂lam with hΦ
  have hc : Continuous Φ := by
    refine cont_cpt lam (h := fun z : (S × G) × (S ⊓ Kc : Subgroup G) => F (π z.1.1 * π ⟨z.2, z.2.2.1⟩) * ψ ((z.2 : G)⁻¹ * z.1.2)) ?_
    have : Continuous fun z : (S × G) × (S ⊓ Kc : Subgroup G) => (⟨z.2, z.2.2.1⟩ : S) :=
      (continuous_subtype_val.comp continuous_snd).subtype_mk _
    fun_prop
  have hw : ∀ (q : S), ∀ c ∈ Kc, Φ (⟨p (q * c), hp _⟩, k (q * c)) = Φ (q, c) := by
    intro q c hc
    have e := he (q * c)
    have e1 : (q : G)⁻¹ * p (q * c) = c * (k (q * c))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]; exact e.symm
    let u₀ : (S ⊓ Kc : Subgroup G) := ⟨(q : G)⁻¹ * p (q * c), S.mul_mem (S.inv_mem q.2) (hp _), e1 ▸ Kc.mul_mem hc (Kc.inv_mem (hk _))⟩
    simp only [hΦ]
    rw [← integral_mul_left_eq_self (fun u : (S ⊓ Kc : Subgroup G) => F (π q * π ⟨u, u.2.1⟩) * ψ ((u : G)⁻¹ * c)) u₀]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have a1 : π q * π ⟨(u₀ * u : (S ⊓ Kc : Subgroup G)), (u₀ * u).2.1⟩ = π ⟨p (q * c), hp _⟩ * π ⟨u, u.2.1⟩ := by
      rw [← map_mul, ← map_mul]
      exact congrArg π (Subtype.ext (by show (q : G) * ((q : G)⁻¹ * p (q * c) * u) = p (q * c) * u; group))
    have a2 : ((u₀ * u : (S ⊓ Kc : Subgroup G)) : G)⁻¹ * c = (u : G)⁻¹ * k (q * c) := by
      show ((q : G)⁻¹ * p (q * c) * u)⁻¹ * c = _
      rw [e1]; group
    simp only [a1, a2]
  refine ⟨fun g => Φ (⟨p g, hp g⟩, k g), ?_, fun q c hc => hw q c hc⟩
  have hm : Continuous fun z : S × Kc => (z.1 : G) * z.2 := by fun_prop
  have hcl : IsClosedMap fun z : S × Kc => (z.1 : G) * z.2 := by
    have h1 : IsClosedMap (Prod.map (Subtype.val : S → G) (id : Kc → Kc)) :=
      (hS.isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id).isClosedMap
    let e : G × Kc ≃ₜ G × Kc :=
      { toFun := fun z => (z.1 * z.2, z.2), invFun := fun z => (z.1 * (z.2 : G)⁻¹, z.2)
        left_inv := fun z => by simp, right_inv := fun z => by simp }
    exact (isClosedMap_fst_of_compactSpace.comp e.isClosedMap).comp h1
  have hq := hcl.isQuotientMap hm fun g => ⟨(⟨p g, hp g⟩, ⟨k g, hk g⟩), (he g).symm⟩
  rw [hq.continuous_iff]
  have : (fun g => Φ (⟨p g, hp g⟩, k g)) ∘ (fun z : S × Kc => (z.1 : G) * z.2) = fun z => Φ (z.1, z.2) :=
    funext fun z => hw z.1 z.2 z.2.2
  rw [this]
  fun_prop
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.KX
