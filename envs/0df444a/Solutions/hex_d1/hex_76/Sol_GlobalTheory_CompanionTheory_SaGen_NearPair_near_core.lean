-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NearPair.near_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:07.872239+00:00
-- url     : https://prove2.me/submissions/ad5b5886-5f31-46bc-90db-1d082ba007ae

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
import Theorems.hex_08.hex_4a.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_pair_facts
import Theorems.hex_97.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_hform
import Theorems.hex_49.hex_88.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_contAt_pair
import Theorems.hex_e6.hex_7a.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_near_unit
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.NearPair
theorem _root_.solution (c : R →+* R) (hc : ∀ x, c (c x) = x) (hcC : Continuous c) (Jm : Matrix (Fin M) (Fin M) R)
    (hJR : ∀ i j, c (Jm j i) = Jm i j)
    (hinv : ∀ u₀ : R, IsUnit u₀ → ∃ g : R → R, ContinuousAt g u₀ ∧ ∀ᶠ u in 𝓝 u₀, u * g u = 1)
    (a₀ b₀ : Fin M → R) (x : Formalism.UG.UJ c Jm)
    (hx : IsQPairOf c Jm a₀ b₀ ((x.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R))
    (V : Set (Formalism.UG.UJ c Jm)) (hV : V ∈ 𝓝 x) :
    ∀ᶠ p in 𝓝 (a₀, b₀), ∃ x' ∈ V,
      IsQPairOf c Jm p.1 p.2 ((x'.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) := by
  obtain ⟨l, ka, kb, hua, hub, hl, hka, hkb, hX⟩ := hx
  have hhC := continuous_hform c hcC Jm
  obtain ⟨ga, hgaC, hga⟩ := hinv _ hua
  obtain ⟨gb, hgbC, hgb⟩ := hinv _ hub
  let hh : (Fin M → R) → R := fun a => Formalism.UG.hform c Jm a a
  let p₀ : (Fin M → R) × (Fin M → R) := (a₀, b₀)
  let A : (Fin M → R) × (Fin M → R) → R := fun p => (l - 1) * ga (hh p.1)
  let B : (Fin M → R) × (Fin M → R) → R := fun p => (c l - 1) * gb (hh p.2)
  have hAC : ContinuousAt A p₀ := continuousAt_const.mul
    (ContinuousAt.comp (f := fun p : (Fin M → R) × (Fin M → R) => hh p.1) (g := ga) hgaC
      (hhC.comp continuous_fst).continuousAt)
  have hBC : ContinuousAt B p₀ := continuousAt_const.mul
    (ContinuousAt.comp (f := fun p : (Fin M → R) × (Fin M → R) => hh p.2) (g := gb) hgbC
      (hhC.comp continuous_snd).continuousAt)
  have E1 : ∀ᶠ p in 𝓝 p₀, hh p.1 * ga (hh p.1) = 1 :=
    ((hhC.comp continuous_fst).continuousAt (x := p₀)).eventually hga
  have E2 : ∀ᶠ p in 𝓝 p₀, hh p.2 * gb (hh p.2) = 1 :=
    ((hhC.comp continuous_snd).continuousAt (x := p₀)).eventually hgb
  have hA0 : A p₀ = ka := by
    have h1 : hh a₀ * ga (hh a₀) = 1 := E1.self_of_nhds
    have h2 : ka * hh a₀ = l - 1 := hka
    change (l - 1) * ga (hh a₀) = ka
    rw [← h2]
    linear_combination ka * h1
  have hB0 : B p₀ = kb := by
    have h1 : hh b₀ * gb (hh b₀) = 1 := E2.self_of_nhds
    have h2 : kb * hh b₀ = c l - 1 := hkb
    change (c l - 1) * gb (hh b₀) = kb
    rw [← h2]
    linear_combination kb * h1
  let X : (Fin M → R) × (Fin M → R) → Matrix (Fin M) (Fin M) R :=
    fun p => qr c Jm p.1 (A p) * qr c Jm p.2 (B p)
  let Y : (Fin M → R) × (Fin M → R) → Matrix (Fin M) (Fin M) R :=
    fun p => qr c Jm p.2 (c (B p)) * qr c Jm p.1 (c (A p))
  have hXC : ContinuousAt X p₀ :=
    contAt_pair c hcC Jm p₀ Prod.fst Prod.snd A B continuousAt_fst continuousAt_snd hAC hBC
  have hYC : ContinuousAt Y p₀ :=
    contAt_pair c hcC Jm p₀ Prod.snd Prod.fst (fun p => c (B p)) (fun p => c (A p)) continuousAt_snd continuousAt_fst
      (hcC.continuousAt.comp hBC) (hcC.continuousAt.comp hAC)
  have hu : ((x.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) = qr c Jm a₀ ka * qr c Jm b₀ kb := hX
  have hX0 : X p₀ = ((x.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) := by
    rw [hu]
    change qr c Jm a₀ (A p₀) * qr c Jm b₀ (B p₀) = _
    rw [hA0, hB0]
  have hXY0 : X p₀ * Y p₀ = 1 := by
    change (qr c Jm a₀ (A p₀) * qr c Jm b₀ (B p₀)) * (qr c Jm b₀ (c (B p₀)) * qr c Jm a₀ (c (A p₀))) = 1
    rw [hA0, hB0]
    exact (pair_facts c hc Jm hJR hua hub hl hka hkb).1
  have key : ∀ᶠ p in 𝓝 p₀, IsUnit (Formalism.UG.hform c Jm p.1 p.1) ∧ IsUnit (Formalism.UG.hform c Jm p.2 p.2) ∧
      A p * Formalism.UG.hform c Jm p.1 p.1 = l - 1 ∧ B p * Formalism.UG.hform c Jm p.2 p.2 = c l - 1 := by
    filter_upwards [E1, E2] with p h1 h2
    refine ⟨isUnit_iff_exists_inv.2 ⟨_, h1⟩, isUnit_iff_exists_inv.2 ⟨_, h2⟩, ?_, ?_⟩
    · change (l - 1) * ga (hh p.1) * hh p.1 = l - 1
      linear_combination (l - 1) * h1
    · change (c l - 1) * gb (hh p.2) * hh p.2 = c l - 1
      linear_combination (c l - 1) * h2
  have hfac : ∀ᶠ p in 𝓝 p₀, X p * Y p = 1 ∧ Y p * X p = 1 ∧ Formalism.UG.cT c (X p) * Jm * X p = Jm := by
    filter_upwards [key] with p ⟨h1, h2, h3, h4⟩
    exact pair_facts c hc Jm hJR h1 h2 hl h3 h4
  filter_upwards [near_unit c Jm x V hV X Y p₀ hXC hYC hX0 hXY0 hfac, key] with p ⟨x', hx'V, hx'⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨x', hx'V, l, A p, B p, h1, h2, hl, h3, h4, hx'⟩
end GlobalTheory.CompanionTheory.SaGen.NearPair
