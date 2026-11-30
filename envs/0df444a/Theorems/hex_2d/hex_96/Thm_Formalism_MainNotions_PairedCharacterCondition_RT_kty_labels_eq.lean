-- Prove2me | Theorems.hex_2d.hex_96.Thm_Formalism_MainNotions_PairedCharacterCondition_RT_kty_labels_eq
-- name    : Formalism.MainNotions.PairedCharacterCondition.RT.kty_labels_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:58.408477+00:00
-- url     : https://prove2.me/theorems/2d962298-71d1-5ad5-8aaa-23d4e5a8406a
-- title:
--   RT: kty labels eq
-- statement:
--   The RT construction uses the kty labels eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L457-L483
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FourthHypothesisOfLifting.lean#L457-L483

import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_2c.hex_96.Def_Formalism_SharpRestriction_LevelLetterCocycles_FourthHypothesisOfLifting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.RT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Polynomial CategoryTheory Formalism.MainNotions.PairedCharacterCondition
variable {D : D7}

theorem Formalism.MainNotions.PairedCharacterCondition.RT.kty_labels_eq (P : Pend D) (hT : LzCompatibility P) (h : AdmDepthZeroTypes (D := D))
    (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k) (PI : D.naut.AV i) (τ₁ τ₂ : (P.lz k).Irr D.R.r)
    (h1 : τ₁ ∈ P.kty i PI k v) (h2 : τ₂ ∈ P.kty i PI k v)
    (s1 : Squarefree ((P.lz k).lab τ₁)) (s2 : Squarefree ((P.lz k).lab τ₂))
    (a1 : ∀ u : (ZMod (D.host.g k))ˣ, u = chiJ D i k v ∨ u = (chiJ D i k v)⁻¹ →
      ¬ ((P.lz k).lab τ₁).IsRoot (u : ZMod (D.host.g k)))
    (a2 : ∀ u : (ZMod (D.host.g k))ˣ, u = chiJ D i k v ∨ u = (chiJ D i k v)⁻¹ →
      ¬ ((P.lz k).lab τ₂).IsRoot (u : ZMod (D.host.g k))) :
    (P.lz k).lab τ₁ = (P.lz k).lab τ₂ := by sorry
