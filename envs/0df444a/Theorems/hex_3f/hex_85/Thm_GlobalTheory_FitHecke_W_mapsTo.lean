-- Prove2me | Theorems.hex_3f.hex_85.Thm_GlobalTheory_FitHecke_W_mapsTo
-- name    : GlobalTheory.FitHecke.W_mapsTo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:46:46.547095+00:00
-- url     : https://prove2.me/theorems/3f854eee-dd51-562f-b69f-b4860e07fefc
-- title:
--   Fit Hecke: W maps To
-- statement:
--   The Fit Hecke construction uses the W maps To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SideMultiplicityFamily.lean#L20-L25

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
open Formalism.L2.NCov Module Module.End
variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O] {S : Set (End K V)}

theorem GlobalTheory.FitHecke.W_mapsTo (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) (χ : Algebra.adjoin O S → K) (t : Algebra.adjoin O S)
    {x : V} (hx : x ∈ W (Algebra.adjoin O S) χ) : (t : End K V) x ∈ W (Algebra.adjoin O S) χ := by sorry
