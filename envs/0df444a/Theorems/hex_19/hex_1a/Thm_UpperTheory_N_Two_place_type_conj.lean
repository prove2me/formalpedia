-- Prove2me | Theorems.hex_19.hex_1a.Thm_UpperTheory_N_Two_place_type_conj
-- name    : UpperTheory.N.Two.place_type_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:38.380421+00:00
-- url     : https://prove2.me/theorems/191a77ce-1cd8-5ae8-b9bb-6c786ea7677b
-- title:
--   Two: place type conj
-- statement:
--   The Two construction uses the place type conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoRoot.lean#L109-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoRoot.lean#L109-L152

import Mathlib
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugate
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwoRoot
import Theorems.hex_e0.hex_52.Thm_GlobalTheory_SplitType_place_type_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory.SplitRowProbe GlobalTheory.SplitType
open UpperTheory UpperTheory.N UpperTheory.N.Two
variable (D : D7) (i : D.nd.Loc)

theorem UpperTheory.N.Two.place_type_conj (h2 : D.nd.l i = 2)
    (w w' : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
    (hw' : w' ∈ placesOver D.host.E (D.nd.l i)) (hc : IsConjPl D.host w w') :
    (PlIn (N := D.nd) D.nbr i true w hw ∧ PlIn (N := D.nd) D.nbr i false w' hw') ∨
      (PlIn (N := D.nd) D.nbr i false w hw ∧ PlIn (N := D.nd) D.nbr i true w' hw') := by sorry
