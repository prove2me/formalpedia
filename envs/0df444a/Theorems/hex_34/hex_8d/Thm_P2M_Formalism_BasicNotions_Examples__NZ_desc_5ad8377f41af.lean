-- Prove2me | Theorems.hex_34.hex_8d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_desc_5ad8377f41af
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_desc_5ad8377f41af
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:56.583482+00:00
-- url     : https://prove2.me/theorems/348df238-62be-5756-bf27-c77247a436d3
-- title:
--   P2 M Formalism Basic Notions Examples  NZ desc 5ad8377f41af: P2 M Formalism Basic Notions Examples  NZ desc 5ad8377f41af
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ desc 5ad8377f41af construction uses the P2 M Formalism Basic Notions Examples  NZ desc 5ad8377f41af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColE.lean#L19-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColE.lean#L19-L83

import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
import Definitions.hex_01.hex_37.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical Module
variable {A K : Type*} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : HeightOneSpectrum A)
  {O Kf : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [IsFractionRing O Kf]
  (σ : K →+* Kf) (hσ : ∀ x : K, w.valuation K x ≤ 1 ↔ σ x ∈ Set.range (algebraMap O Kf))
include hσ

theorem P2M_Formalism_BasicNotions_Examples__NZ_desc_5ad8377f41af {V W ι : Type*} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
    [AddCommGroup W] [Module Kf W] [Module O W] [IsScalarTower O Kf W]
    (φ : V →+ W) (hφ : ∀ (a : K) x, φ (a • x) = σ a • φ x) (b : Basis ι K V)
    (hb : LinearIndependent Kf (φ ∘ b)) (B : Submodule A V) (x : V)
    (hx : φ x ∈ Submodule.span O (φ '' (B : Set V))) : ∃ s : A, s ∉ w.asIdeal ∧ s • x ∈ B := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«desc» := P2M_Formalism_BasicNotions_Examples__NZ_desc_5ad8377f41af
