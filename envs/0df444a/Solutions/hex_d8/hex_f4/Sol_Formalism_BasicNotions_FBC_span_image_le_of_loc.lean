-- Prove2me | solution 1 for Formalism.BasicNotions.FBC.span_image_le_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:35.589393+00:00
-- url     : https://prove2.me/submissions/ab544337-732e-42b1-94f2-d80cc5b96b8e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_d3.hex_7f.Thm_Formalism_BasicNotions_FBC_toO_spec
import Theorems.hex_2f.hex_06.Thm_Formalism_BasicNotions_FBC_isUnit_toO_iff
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing
open IsDedekindDomain IsDiscreteValuationRing
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
include hσ
namespace Formalism.BasicNotions.FBC
theorem _root_.solution {V W : Type*} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W]
    (φ : V →+ W) (hφ : ∀ (a : K) x, φ (a • x) = σ a • φ x) (T : Set V) (N : Submodule A V)
    (h : ∀ x ∈ T, ∃ s : A, s ∉ w.asIdeal ∧ s • x ∈ N) :
    Submodule.span O (φ '' T) ≤ Submodule.span O (φ '' (N : Set V)) := by
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hsx⟩ := h x hx
  obtain ⟨v, hv⟩ := (isUnit_toO_iff w σ hσ s).2 hs
  have h1 : φ (s • x) = (v : O) • φ x := by
    rw [← algebraMap_smul K s x, hφ, ← toO_spec w σ hσ s, algebraMap_smul, hv]
  have h2 : φ x = ((v⁻¹ : Oˣ) : O) • φ (s • x) := by
    rw [h1, smul_smul, Units.inv_mul, one_smul]
  rw [SetLike.mem_coe, h2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hsx, rfl⟩)
end Formalism.BasicNotions.FBC
