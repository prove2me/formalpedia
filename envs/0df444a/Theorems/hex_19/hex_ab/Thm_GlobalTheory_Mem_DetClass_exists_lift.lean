-- Prove2me | Theorems.hex_19.hex_ab.Thm_GlobalTheory_Mem_DetClass_exists_lift
-- name    : GlobalTheory.Mem.DetClass.exists_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:49:24.381648+00:00
-- url     : https://prove2.me/theorems/19abc950-173f-5018-acc1-e2ea5b0fb07c
-- title:
--   Det Class: exists lift
-- statement:
--   The Det Class construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90RangeEqNormOneOfIsQuad.lean#L257-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90RangeEqNormOneOfIsQuad.lean#L257-L292

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open Formalism.L2.DIV (AfE RInt h90 U1 conjId)
open Formalism.UG (sigR)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DetClass
variable {L : Type} [Field L] [NumberField L]
variable {F : Type} [Field F] [NumberField F] [Algebra F L]

theorem GlobalTheory.Mem.DetClass.exists_lift {σ : L →ₐ[F] L} (htr : ∀ x, ∃ t : F, x + σ x = algebraMap F L t) (hrange : (h90 σ).range = U1 σ)
    (ι : AfE F L ≃+* FiniteAdeleRing (𝓞 L) L) (K : Subgroup (Ideles L))
    (hK : ∀ (a : Ideles L) (t : FiniteAdeleRing (𝓞 F) F), (a : AdeleRing (𝓞 L) L).2 = ι (1 ⊗ₜ[F] t) → a ∈ K) :
    ∃ f : U1 σ →* Ideles L ⧸ K, Function.Surjective f ∧ ∀ (x : (AfE F L)ˣ) (h : h90 σ x ∈ U1 σ) (a : Ideles L),
      (a : AdeleRing (𝓞 L) L).2 = ι (x : AfE F L) → f ⟨_, h⟩ = QuotientGroup.mk a := by sorry
