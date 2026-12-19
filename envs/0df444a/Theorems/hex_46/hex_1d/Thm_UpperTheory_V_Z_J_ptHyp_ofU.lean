-- Prove2me | Theorems.hex_46.hex_1d.Thm_UpperTheory_V_Z_J_ptHyp_ofU
-- name    : UpperTheory.V.Z.J.ptHyp_ofU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T03:17:44.836483+00:00
-- url     : https://prove2.me/theorems/461d7ba9-688c-5b90-ae02-00b4422b44ef
-- title:
--   J: pt Hyp of U
-- statement:
--   The J construction uses the pt Hyp of U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/PtHypU.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/WeightInfinitesimalCharacters/PtHypU.lean#L9-L34

import Definitions.hex_ba.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_GaloisRepresentationTypes_MapReducibleThreeDim
import Definitions.hex_ee.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_TypeIIOfBlochKatoLocalPoint
import Definitions.hex_52.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_PtHypU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3

theorem UpperTheory.V.Z.J.ptHyp_ofU :
    U3.CohInp → Z.Kato.KatoTwo → Th.RigI → Th.RigII → ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {K : Type} [Field K] [NumberField K] [Algebra K Ω]
      {l : ℕ} [Fact l.Prime] {c : Coef l} {N : ℕ} [NeZero N] {e : ℕ} {ψ : DirichletCharacter c.O N} (D : Dat Ω K c e ψ) {U : D.ULoc} {g₁ : G ℚ Ω}, D.Marked g₁ → ∀ (S : D.Ring U g₁), ∀ [IsCMField K] (ι : Qbar l ≃+* ℂ), Aut.AutB D ι g₁ → Aut.LemW D ι g₁ →
      ∀ x₀ : S.R →ₐ[c.O] c.O, IsBase D.η D.Ψ S.r.hom x₀ → PtHyp D.η S.r.hom x₀ := by sorry
