-- Prove2me | Theorems.hex_32.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_exists_lift
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:37:14.428212+00:00
-- url     : https://prove2.me/theorems/32fd96a6-68bc-52c0-9c75-00a7d6b0f30c
-- title:
--   Perm Cpt: exists lift
-- statement:
--   The Perm Cpt construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTiesDistinctGeneric.lean#L136-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeTiesDistinctGeneric.lean#L136-L195

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits

theorem GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_lift {X : Scheme.{0}} {O F : Type} [CommRing O] [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (s : X ⟶ Sp O) (hs : IsProjOver s) (β : O →+* F) (hβ : Mono (spMap β))
    {W : Scheme.{0}} (jQ : W ⟶ pullback s (spMap β)) [IsOpenImmersion jQ] (hd : Dense (Set.range jQ))
    {Ω₀ Ω : Type} [Field Ω₀] [Field Ω] (ξ₀ : Sp Ω₀ ⟶ X) (h₀ : IsCptGen ξ₀) (fn : Ω₀ →+* Ω) (cst : F →+* Ω)
    (hover : spMap fn ≫ ξ₀ ≫ s = spMap (cst.comp β)) :
    ∃ x : Sp Ω₀ ⟶ W, x ≫ jQ ≫ pullback.fst _ _ = ξ₀ ∧ spMap fn ≫ x ≫ jQ ≫ pullback.snd _ _ = spMap cst ∧
      Function.Bijective (Scheme.stalkClosedPointTo x).hom := by sorry
