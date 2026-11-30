-- Prove2me | Theorems.hex_36.hex_40.Thm_UpperTheory_V_B4_coefMap_single
-- name    : UpperTheory.V.B4.coefMap_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:41.807503+00:00
-- url     : https://prove2.me/theorems/364020ac-dc35-4225-b93d-6516fcc16059
-- title:
--   B4: coef Map single
-- statement:
--   The B4 construction uses the coef Map single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/CoefMapSingle.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerElements/CoefMapSingle.lean#L62-L64

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_73.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_CoefMapSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.B4
open UpperTheory.V.Bern
variable {G Γ : Type} [CommGroup G] [CommGroup Γ]

theorem UpperTheory.V.B4.coefMap_single (R : Type) [CommRing R] (g : Γ) (n : ℤ) :
    coefMap R Γ (MonoidAlgebra.single g n) = MonoidAlgebra.single g (n : R) := by sorry
