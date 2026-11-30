-- Prove2me | Theorems.hex_43.hex_cb.Thm_GlobalTheory_UnramHom_length_le_classNumber
-- name    : GlobalTheory.UnramHom.length_le_classNumber
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:17:10.817234+00:00
-- url     : https://prove2.me/theorems/43cbdb3c-c880-5161-a83e-e10a4177f781
-- title:
--   Unram Hom: length le class Number
-- statement:
--   The Unram Hom construction uses the length le class Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexDvdClassNumber.lean#L172-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexDvdClassNumber.lean#L172-L201

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.UnramHom

theorem GlobalTheory.UnramHom.length_le_classNumber : GlobalTheory.Published.GlobalArtinReciprocity →
    ∀ (D : D7) (i : D.nd.Loc) (C : Submodule (D.nd.O i) (GE D.nd → KOG (D.nd.O i) 1)),
      C ≤ Z1 (WKG (chiRatO D.nd i 1)) → (∀ v, resIne i C v = ⊥) →
      Module.length (D.nd.O i) ↥C ≤
        lenQ i ((D.nd.l i : ℕ) : D.nd.O i) * ((padicValNat (D.nd.l i) (hE D.host) : ℕ) : ℕ∞) := by sorry
