-- Prove2me | Theorems.hex_44.hex_36.Thm_GlobalTheory_SymLevelDatum_maps_iff
-- name    : GlobalTheory.SymLevelDatum.maps_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:14:26.606137+00:00
-- url     : https://prove2.me/theorems/4436864e-4a4d-50eb-a68f-a31cbd701563
-- title:
--   Sym Level Datum: maps iff
-- statement:
--   The Sym Level Datum construction uses the maps iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L28-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L28-L58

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

theorem GlobalTheory.SymLevelDatum.maps_iff (hq : q ≠ 0) {N' N : ℕ} (e' e : ℕ → ℤ) (x : HomE E N' N) :
    (∀ y ∈ sclLat P q N' e', x y ∈ sclLat P q N e) ↔
      ∀ (l : Fin N) (l' : Fin N'), IntAt P (x (eN E N' l'.1) l * (q : E) ^ (e' l'.1 - e l.1)) := by sorry
