-- Prove2me | Theorems.hex_2a.hex_bd.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_infEmb_sig
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.infEmb_sig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:50.404726+00:00
-- url     : https://prove2.me/theorems/2abd307d-6040-5943-bdca-3df0156e6758
-- title:
--   Stab Fin: inf Emb sig
-- statement:
--   The Stab Fin construction uses the inf Emb sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L534-L548
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/PClassDecomp.lean#L534-L548

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.infEmb_sig (σ : E →ₐ[F] E) (hσ : ∀ a, σ a = star a)
    (hfix : ∀ x : F, star (algebraMap F E x) = algebraMap F E x)
    (τ : E →+* ℂ) (hτs : ∀ a, τ (star a) = starRingEnd ℂ (τ a)) (θ : Ainf F ⊗[F] E →+* ℂ)
    (hθ : IsInfEmb τ θ) (x : Ainf F ⊗[F] E) :
    θ (Algebra.TensorProduct.map (AlgHom.id F (Ainf F)) σ x) = starRingEnd ℂ (θ x) := by sorry
