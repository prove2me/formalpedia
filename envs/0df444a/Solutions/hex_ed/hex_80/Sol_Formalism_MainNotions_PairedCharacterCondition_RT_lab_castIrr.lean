-- Prove2me | solution 1 for Formalism.MainNotions.PairedCharacterCondition.RT.lab_castIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:36:27.162364+00:00
-- url     : https://prove2.me/submissions/6774d490-d48b-48f2-bf81-75f003d4c40b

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
open Formalism.IrreducibleCountingLemmas.TYPES
namespace Formalism.MainNotions.PairedCharacterCondition.RT
theorem _root_.solution {g : ℕ} (L : LzData g) {a a' : ℕ} (h : a = a') (τ : L.Irr a) :
    L.lab (castIrr L h τ) = L.lab τ := by
  subst h
  rfl
end Formalism.MainNotions.PairedCharacterCondition.RT
