-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Adapted.isAdapted_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:06:10.408274+00:00
-- url     : https://prove2.me/submissions/fc7f8e3d-3ae8-4cd1-ab3e-3196cf81bc21

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_3f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMaxEvenAdaptedLattice
import Theorems.hex_9d.hex_6e.Thm_GlobalTheory_CompanionTheory_KFin_Adapted_smul_mem_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Adapted
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R}
  {V : Type} [AddCommGroup V] [Module R V] {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Adapted
theorem _root_.solution {r : ℕ} {x y : Fin r → V} {L : Submodule 𝔬 V} (hE : IsEvenInt c 𝔬 h L)
    (hx : ∀ i, x i ∈ L) (hy : ∀ i, y i ∈ L) : IsAdapted 𝔬 h x y L := by
  intro z
  constructor
  · intro hz
    have ha : ∀ i, h (x i) z ∈ 𝔬 := fun i => hE.1 _ (hx i) _ hz
    have hb : ∀ i, h (y i) z ∈ 𝔬 := fun i => hE.1 _ (hy i) _ hz
    refine ⟨ha, hb, L.sub_mem (L.sub_mem hz ?_) ?_⟩
    · exact L.sum_mem fun i _ => smul_mem_of (hb i) (hx i)
    · exact L.sum_mem fun i _ => smul_mem_of (ha i) (hy i)
  · rintro ⟨ha, hb, hz⟩
    have e : z = (z - ∑ i, h (y i) z • x i - ∑ i, h (x i) z • y i) + ∑ i, h (y i) z • x i
        + ∑ i, h (x i) z • y i := by abel
    rw [e]
    refine L.add_mem (L.add_mem hz ?_) ?_
    · exact L.sum_mem fun i _ => smul_mem_of (hb i) (hx i)
    · exact L.sum_mem fun i _ => smul_mem_of (ha i) (hy i)
end GlobalTheory.CompanionTheory.KFin.Adapted
