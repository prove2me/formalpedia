-- Prove2me | Theorems.hex_1d.hex_17.Thm_GlobalTheory_SymLevelDatum_maps_lamY_iff
-- name    : GlobalTheory.SymLevelDatum.maps_lamY_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:25:51.774239+00:00
-- url     : https://prove2.me/theorems/1d17905d-16ec-5289-bcef-6c665fb8b283
-- title:
--   Sym Level Datum: maps lam Y iff
-- statement:
--   The Sym Level Datum construction uses the maps lam Y iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L68-L84

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)

theorem GlobalTheory.SymLevelDatum.maps_lamY_iff (hq : q ≠ 0) {k c' n' c n : ℕ} (hk' : k ≤ n') (hk : k ≤ n) (ex' ex : ℕ → ℕ)
    (x : HomE E (n' + c') (n + c)) :
    (∀ y ∈ lamY P q n' c' ex', x y ∈ lamY P q n c ex) ↔
      ∀ p p', p < n + c → p' < n' + c' → IntAt P (entB q k c' n' c n ex' ex x p p') := by sorry
